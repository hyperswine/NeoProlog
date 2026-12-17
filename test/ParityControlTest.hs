{-# LANGUAGE OverloadedStrings #-}

module ParityControlTest (parityControlGroup) where

import Control.Monad (forM_)
import Data.Word (Word64)
import GHC.Float (castDoubleToWord64)
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import qualified Infera.Engine.Reference as Reference
import Infera.Error
import Infera.Infer (inferProgram)
import qualified Infera.Core as Core
import Infera.Program
import Infera.Syntax
import Infera.Unify (canonicalize, emptySubst)

data ObservedTerm
  = OAtom String | OVar VarId | OInt Integer | OFloat Word64
  | OChar Char | OString String | OCompound String [ObservedTerm]
  deriving (Eq, Show)

observeTerm :: Term -> ObservedTerm
observeTerm term = case term of
  Atom value -> OAtom value
  Var value -> OVar value
  IntLit value -> OInt value
  FloatLit value -> OFloat (castDoubleToWord64 value)
  CharLit value -> OChar value
  StrLit value -> OString value
  Compound name arguments -> OCompound name (map observeTerm arguments)

-- Named query variables have stable public identities. Seed canonicalization
-- with all of them, rather than accidentally equating X = Y with X = Z.
canonicalTerms :: Query -> [Term] -> [Term]
canonicalTerms query terms = case fst (canonicalize emptySubst combined) of
  Compound _ roots -> drop (length names) roots
  _ -> error "canonicalizing a compound changed its constructor"
  where
    names = map (Var . snd) (queryNames query)
    combined = Compound "$observations" (names ++ terms)

normalizeError :: Query -> SolveError -> SolveError
normalizeError query err = case err of
  InstantiationError term -> InstantiationError (canonical term)
  ExpectedInteger term -> ExpectedInteger (canonical term)
  ExpectedNumber term -> ExpectedNumber (canonical term)
  ModeError key index term -> ModeError key index (canonical term)
  OutputModeError key index term -> OutputModeError key index (canonical term)
  SortError key index sort term -> SortError key index sort (canonical term)
  CLPTypeError term -> CLPTypeError (canonical term)
  UnboundedDomain term -> UnboundedDomain (canonical term)
  TypeError description term -> TypeError description (canonical term)
  other -> other
  where
    canonical term = case canonicalTerms query [term] of
      [result] -> result
      _ -> error "canonicalization changed the number of roots"

data Event
  = AnswerEvent [(String, ObservedTerm)] [String] [Reference.OutputEvent]
  | ExhaustedEvent
  | ErrorEvent String
  | CutEvent Int
  | IncompleteEvent ObservedTerm
  deriving (Eq, Show)

observe :: Query -> Reference.Search -> [Event]
observe query = map event
  where
    event item = case item of
      Reference.Found state ->
        let answer = Reference.projectAnswer query state
            bindings = Reference.answerBindings answer
            terms = map observeTerm (canonicalTerms query (map snd bindings))
         in AnswerEvent (zip (map fst bindings) terms)
              (Reference.answerResiduals answer) (Reference.answerOutput answer)
      Reference.BranchExhausted -> ExhaustedEvent
      Reference.BranchError err -> ErrorEvent (show (normalizeError query err))
      Reference.CutMarker barrier -> CutEvent barrier
      Reference.ConsumedIncomplete key ->
        IncompleteEvent (observeTerm (fst (canonicalize emptySubst key)))

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

load :: String -> PropertyT IO Program
load source = annotate source >> evalEither (Reference.loadProgramText source)

queryText :: String -> PropertyT IO Query
queryText text = annotate text >> evalEither (parseQuery text)

compareQuery :: Program -> Query -> PropertyT IO Reference.Search
compareQuery program query = do
  let actual = Core.solveQuery program query
  observe query actual === observe query (Reference.solveQuery program query)
  pure actual

compareSource :: String -> String -> PropertyT IO Reference.Search
compareSource source text = do
  program <- load source
  query <- queryText text
  compareQuery program query

expectAnswers :: Query -> Reference.Search -> [String] -> PropertyT IO ()
expectAnswers query items expected = do
  [Reference.showAnswer (Reference.projectAnswer query state)
    | Reference.Found state <- items] === expected
  [show err | Reference.BranchError err <- items] === []
  [() | Reference.BranchExhausted <- items] === []

-- No recursion, builtins or reference adapters are needed by these programs:
-- p2 calls p1, p1 calls p0, and each level has ordinary indexed clauses.
genData :: Gen Term
genData = Gen.choice
  [ Var <$> Gen.int (Range.linear 0 2),
    Atom <$> Gen.element ["a", "b", "c"],
    IntLit <$> Gen.integral (Range.linear (-1) 2),
    Compound "pair" <$> sequence
      [Var <$> Gen.int (Range.linear 0 2), Var <$> Gen.int (Range.linear 0 2)]
  ]

genClause :: Int -> Gen Clause
genClause level = do
  left <- genData
  right <- genData
  extra <- Gen.choice
    [ pure [],
      pure [Compound "unify" [Var 0, Var 1]],
      pure [Compound ";" [Atom "true", Atom "true"]],
      pure [Compound ";" [Atom "fail", Atom "true"]],
      pure [Atom "!"],
      pure [Atom "!", Atom "fail"]
    ]
  body <- if level == 0 then pure extra else do
    a <- genData
    b <- genData
    pure (Compound ("p" ++ show (level - 1)) [a, b] : extra)
  pure (Clause (Compound ("p" ++ show level) [left, right]) body 3)

genAcyclicProgram :: Gen Program
genAcyclicProgram = do
  levels <- mapM (\level -> Gen.list (Range.linear 1 4) (genClause level)) [0 .. 2]
  indexed <- Gen.bool
  pure . inferProgram . buildProgram $
    TLDirective [Atom (if indexed then "index" else "noindex")]
      : [TLDecl (Decl ("p" ++ show level) Nothing [FlagUnsafe] []) | level <- [0 :: Int .. 2]]
      ++ map TLClause (concat levels)

prop_acyclic_native_programs :: Property
prop_acyclic_native_programs = withTests 300 . property $ do
  program <- forAll genAcyclicProgram
  argument <- forAll (Gen.element [Var 0, Atom "a", IntLit 1, Compound "pair" [Var 0, Var 0]])
  let query = Query [Compound "p2" [argument, Var 1]] [("X", 0), ("Y", 1)] 2
  _ <- compareQuery program query
  pure ()

genControl :: Int -> Gen Term
genControl depth = Gen.frequency $
  [(5, leaf)] ++ if depth <= 0 then [] else
    [ (2, Compound "," <$> sequence [child, child]),
      (2, Compound ";" <$> sequence [child, child])
    ]
  where
    child = genControl (depth - 1)
    leaf = Gen.choice
      [ pure (Atom "true"), pure (Atom "fail"), pure (Atom "!"),
        pure (Compound "pick" [Var 0]),
        pure (Compound "pick" [Var 1]),
        pure (Compound "unify" [Var 0, Var 1]),
        Compound "unify" <$> sequence [pure (Var 0), genData],
        pure (Atom "unknown"),
        pure (Var 2)
      ]

prop_generated_control_streams :: Property
prop_generated_control_streams = withTests 300 . property $ do
  goal <- forAll (genControl 3)
  let program = inferProgram (buildProgram
        [TLClause (Clause (Compound "pick" [IntLit value]) [] 0) | value <- [1, 1, 2]])
      query = Query [goal] [("X", 0), ("Y", 1), ("Goal", 2)] 3
  _ <- compareQuery program query
  pure ()

prop_order_aliases_and_failed_heads :: Property
prop_order_aliases_and_failed_heads = unit $ do
  program <- load $ unlines
    [ "p (pair X X) first.",
      "p (pair a b) second.",
      "p (pair a b) second.",
      "shared (pair A B) (pair B A).",
      -- Exclusive on argument 2 only once it is bound: the repeated X binds
      -- in argument 1 first, so the JIT must not commit to the first clause.
      "twice (pair X X) (pair X X).",
      "twice X a."
    ]
  query <- queryText "p (pair a b) Result?"
  items <- compareQuery program query
  expectAnswers query items ["Result = second", "Result = second"]
  aliases <- queryText "shared X Y?"
  shared <- compareQuery program aliases
  observe aliases shared ===
    [AnswerEvent [("X", OCompound "pair" [OVar 2, OVar 3]),
                  ("Y", OCompound "pair" [OVar 3, OVar 2])] [] []]
  distinct <- queryText "X = Y?"
  _ <- compareQuery program distinct
  open <- queryText "twice X Y?"
  both <- compareQuery program open
  length (observe open both) === 2
  pure ()

prop_cut_failure_and_boundaries :: Property
prop_cut_failure_and_boundaries = unit $ do
  program <- load $ unlines
    [ "pick 1.", "pick 2.",
      "local : unsafe.",
      "local X <- pick X, !, fail.",
      "local fallback.",
      "nested : unsafe.",
      "nested X <- (pick X, ! ; X = fallback)."
    ]
  forM_
    [ "local X?", "(pick X, !, fail ; X = fallback)?", "nested X?",
      "call (pick X, !), pick Y?", "once (pick X, !), pick Y?",
      "(call (pick X, !, fail) ; X = fallback)?",
      "(not (pick X, !, fail) ; X = fallback)?"
    ] $ \text -> queryText text >>= compareQuery program >> pure ()

prop_contracts_before_commit :: Property
prop_contracts_before_commit = unit $ do
  program <- load $ unlines
    [ "p : semidet (int: =>).", "p X.", "p 7.", "p 8.",
      "det_bad : det (int: =>).", "det_bad X.", "det_bad X <- fail.",
      "multi_bad : multi (int: =>).", "multi_bad X.",
      "multi_fail : multi (any: <=>).", "multi_fail _ <- fail.",
      "det_fail : det (any: <=>).", "det_fail _ <- fail.",
      "input : semidet (int: <=).", "input _."
    ]
  forM_ ["p X?", "det_bad X?", "multi_bad X?", "multi_fail X?", "det_fail X?",
          "input X?", "input atom?"] $ \text ->
    queryText text >>= compareQuery program >> pure ()
  query <- queryText "p X?"
  let events = observe query (Core.solveQuery program query)
  length [() | ErrorEvent _ <- events] === 1
  [Reference.showAnswer (Reference.projectAnswer query state)
    | Reference.Found state <- Core.solveQuery program query] === ["X = 7"]

prop_findall_variable_sharing :: Property
prop_findall_variable_sharing = unit $ do
  -- The current resolver's findall shares entry variables. An engine change
  -- must not quietly introduce fresh-copy semantics as a side effect.
  forM_
    [ "findall X true L, X = shared?",
      "findall (pair X Y) (Y = X ; true) L, X = shared?",
      "X = (box Y), findall X true L, Y = shared?",
      "findall X fail L?"
    ] $ \text -> do
      _ <- compareSource "" text
      pure ()

prop_shallow_control_syntax :: Property
prop_shallow_control_syntax = unit $ do
  -- A disjunct written as a variable is a call of its own, so a condition it
  -- holds does not discard the other disjunct. 'call' is different: the term
  -- it runs already contains the condition.
  let conditional = Compound "->" [Atom "true", Atom "fail"]
      query = Query
        [Compound "unify" [Var 0, conditional], Compound ";" [Var 0, Atom "true"]]
        [("Goal", 0)] 1
  items <- compareQuery emptyProgram query
  length [() | Reference.Found _ <- items] === 1
  forM_
    [ ("G = (H ; X = otherwise), H = (true -> X = then), call G?", 1),
      ("(G = (true -> X = then), (G ; X = otherwise))?", 2)
    ] $ \(text, count) -> do
      parsed <- queryText text
      answers <- compareQuery emptyProgram parsed
      length [() | Reference.Found _ <- answers] === (count :: Int)
  forM_
    [ ("G = (H ; X = otherwise), H = (true -> X = then), once (G, X = otherwise)?", 0),
      ("G = (H ; X = otherwise), H = (true -> X = then), not (G, X = otherwise)?", 1),
      ("G = (H ; X = otherwise), H = (true -> X = then), findall X G L?", 1)
    ] $ \(text, count) -> do
      parsed <- queryText text
      answers <- compareQuery emptyProgram parsed
      length [() | Reference.Found _ <- answers] === count
  callerCutProgram <- load $ unlines
    ["run : unsafe.", "run G first <- G.", "run _ second."]
  let callerCutQuery = Query
        [Compound ";" [Compound "run" [Atom "!", Var 0],
          Compound "unify" [Var 0, Atom "otherwise"]]] [("X", 0)] 1
  callerCutAnswers <- compareQuery callerCutProgram callerCutQuery
  -- A cut passed as an argument is data until it is called, and then it cuts
  -- only that call, not the clause or query that wrote it.
  expectAnswers callerCutQuery callerCutAnswers ["X = first", "X = second", "X = otherwise"]
  forM_ ["semidet", "det"] $ \determinism ->
    forM_ ["G", "forward G"] $ \invocation -> do
      committingProgram <- load $ unlines
        [ "run : " ++ determinism ++ " unsafe (any: <=>) (any: <=>).",
          "forward : nondet unsafe (any: <=>).", "forward G <- G.",
          "run G first <- " ++ invocation ++ ".", "run _ second."
        ]
      committed <- compareQuery committingProgram callerCutQuery
      expectAnswers callerCutQuery committed ["X = first", "X = otherwise"]

parityControlGroup :: Group
parityControlGroup = Group "engine parity: control"
  [ ("acyclic_native_programs", prop_acyclic_native_programs)
  , ("generated_control_streams", prop_generated_control_streams)
  , ("order_aliases_and_failed_heads", prop_order_aliases_and_failed_heads)
  , ("cut_failure_and_boundaries", prop_cut_failure_and_boundaries)
  , ("contracts_before_commit", prop_contracts_before_commit)
  , ("findall_variable_sharing", prop_findall_variable_sharing)
  , ("shallow_control_syntax", prop_shallow_control_syntax)
  ]
