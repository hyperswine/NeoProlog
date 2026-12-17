{-# LANGUAGE OverloadedStrings #-}

-- Compare ordered observations against both existing engines, including the
-- generic driver used when the compiler rejects a clause.
module ParityAnswersTest (parityAnswersGroup) where

import Control.Monad (forM_)
import Data.Char (isSpace)
import qualified Data.Map.Strict as Map
import GHC.Float (castDoubleToWord64)
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Infera.CLP (Store (..))
import qualified Infera.Engine.Reference as Reference
import Infera.Error
import qualified Infera.Core as Core
import Infera.Program (Program)
import Infera.Syntax
import Infera.Unify (canonicalize, emptySubst)

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

load :: String -> PropertyT IO Program
load source = annotate source >> evalEither (Reference.loadProgramText source)

queryText :: String -> PropertyT IO Query
queryText source = annotate source >> evalEither (parseQuery source)

-- Derived Term equality cannot observe NaN payloads or signed zero. Replace
-- floats only in test observations, after alias-preserving canonicalization.
scalarBits :: Term -> Term
scalarBits (FloatLit number) = Compound "$float_bits"
  [IntLit (fromIntegral (castDoubleToWord64 number))]
scalarBits (Compound name arguments) = Compound name (map scalarBits arguments)
scalarBits other = other

canonical :: Query -> [Term] -> [Term]
canonical query terms = case fst (canonicalize emptySubst combined) of
  Compound _ roots -> map scalarBits (drop (length names) roots)
  _ -> error "compound canonicalization changed shape"
  where
    names = map (Var . snd) (queryNames query)
    combined = Compound "$observations" (names ++ terms)

normalizeError :: Query -> SolveError -> SolveError
normalizeError query problem = case problem of
  InstantiationError term -> InstantiationError (term' term)
  ExpectedInteger term -> ExpectedInteger (term' term)
  ExpectedNumber term -> ExpectedNumber (term' term)
  ModeError key index term -> ModeError key index (term' term)
  OutputModeError key index term -> OutputModeError key index (term' term)
  SortError key index sort' term -> SortError key index sort' (term' term)
  CLPTypeError term -> CLPTypeError (term' term)
  UnboundedDomain term -> UnboundedDomain (term' term)
  TypeError description term -> TypeError description (term' term)
  other -> other
  where
    term' term = case canonical query [term] of
      [value] -> value
      _ -> error "canonicalization changed root count"

data Event
  = Answer [(String, Term)] [String] [Reference.OutputEvent]
      (Map.Map PredKey [(Term, Int)])
  | Error SolveError | Exhausted | Cut Int | Incomplete Term
  deriving (Eq, Show)

observe :: Query -> Reference.Search -> [Event]
observe query = map event
  where
    event item = case item of
      Reference.Found state ->
        let answer = Reference.projectAnswer query state
            bindings = Reference.answerBindings answer
            dynamic = Map.map (map (\(term, count) -> (scalarBits term, count))) (Reference.ssDynamic state)
         in Answer (zip (map fst bindings) (canonical query (map snd bindings)))
              (Reference.answerResiduals answer) (Reference.answerOutput answer)
              dynamic
      Reference.BranchError problem -> Error (normalizeError query problem)
      Reference.BranchExhausted -> Exhausted
      Reference.CutMarker owner -> Cut owner
      Reference.ConsumedIncomplete key -> Incomplete (scalarBits (fst (canonicalize emptySubst key)))

compareQuery :: Program -> Query -> PropertyT IO Reference.Search
compareQuery program query = do
  let actual = Core.solveQuery program query
  observe query actual === observe query (Reference.solveQuery program query)
  pure actual

compareText :: Program -> String -> PropertyT IO Reference.Search
compareText program source = queryText source >>= compareQuery program

compareMetadata :: Reference.Search -> Reference.Search -> PropertyT IO ()
compareMetadata actual expected = do
  let actualStates = [state | Reference.Found state <- actual]
      expectedStates = [state | Reference.Found state <- expected]
  length actualStates === length expectedStates
  forM_ (zip actualStates expectedStates) $ \(found, original) -> do
    (Reference.ssStore found) {stSubst = emptySubst} ===
      (Reference.ssStore original) {stSubst = emptySubst}
    Reference.ssOutLen found === Reference.ssOutLen original
    Reference.ssOutput found === Reference.ssOutput original
    Reference.ssDynamic found === Reference.ssDynamic original

prop_generated_ordered_first_order_answers :: Property
prop_generated_ordered_first_order_answers = withTests 200 . property $ do
  numbers <- forAll (Gen.list (Range.linear 0 10) (Gen.integral (Range.linear (-3) 3)))
  let source = unlines
        (["<- notable.", "pick _ <- fail.", "shared X (pair X X).",
          "run Result <- pick X, shared X Result."] ++
         ["pick " ++ show number ++ "." | number <- numbers])
  program <- load source
  query <- queryText "run Result?"
  actual <- compareQuery program query
  [term | Reference.Found state <- actual,
    Just term <- [lookup "Result" (Reference.answerBindings (Reference.projectAnswer query state))]] ===
      [Compound "pair" [IntLit number, IntLit number] | number <- numbers]

prop_generated_head_sharing_and_body_variables :: Property
prop_generated_head_sharing_and_body_variables = withTests 200 . property $ do
  numbers <- forAll (Gen.list (Range.linear 0 7) (Gen.integral (Range.linear (-5) 5)))
  shared <- forAll Gen.bool
  program <- load $ unlines
    [ "<- notable.", "copy X X.", "swap (pair X Y) (pair Y X).",
      "chain Input Result <- swap Input Mid, copy Mid Result.",
      "append [] Ys Ys.", "append [X | Xs] Ys [X | Rest] <- append Xs Ys Rest."
    ]
  let value = mkList (map IntLit numbers) Nothing
      right = if shared then Var 0 else Var 1
      query = Query
        [Compound "chain" [Compound "pair" [value, right], Var 2],
         Compound "copy" [Var 2, Var 3]]
        [("A", 0), ("B", 1), ("Result", 2), ("Again", 3)] 4
  actual <- compareQuery program query
  case [Reference.projectAnswer query state | Reference.Found state <- actual] of
    [answer] -> do
      lookup "Result" (Reference.answerBindings answer) === Just (Compound "pair" [right, value])
      lookup "Again" (Reference.answerBindings answer) === lookup "Result" (Reference.answerBindings answer)
    other -> annotateShow other >> failure

prop_generic_control_and_meta_fallback :: Property
prop_generic_control_and_meta_fallback = unit $ do
  program <- load $ unlines
    [ "<- notable.", "pick a.", "pick b.",
      "forward : nondet unsafe (any: <=>).", "forward Goal <- Goal.",
      "local : nondet unsafe (any: <=>).", "local X <- pick X, !.", "local fallback.",
      "conditional X <- (pick X -> true ; X = none).",
      "collect List <- findall X (pick X) List.",
      "effect : unsafe.", "effect X <- (write discarded, fail ; pick X, write X)."
    ]
  forM_
    [ "forward (pick X)?", "forward (once (pick X))?", "local X?",
      "(call (local X, fail) ; X = outer)?", "conditional X?", "collect List?",
      "not (pick absent), pick X?", "findall X (once (pick X)) List?",
      "(pick X, X = b -> pick Y ; Y = none)?", "effect X?",
      "G = (H ; X = otherwise), H = (true -> X = then), forward G?",
      "forward (findall X (pick X) List)?"
    ] $ \text -> compareText program text >> pure ()

prop_stdlib_first_order_execution :: Property
prop_stdlib_first_order_execution = unit $ do
  source <- evalIO (readFile "test/fixtures/legacy-stdlib.infera")
  let definitions = unlines [line | line <- lines source, case dropWhile isSpace line of
        '>' : _ -> False
        _ -> True]
  program <- load ("<- notable.\n" ++ definitions)
  forM_
    [ "append Left Right [1,2,3]?", "reverse [1,2,3,4] Result?",
      "length [a,b,c] N?", "nth [a,b,c] 1 X?", "last [a,b,c] X?",
      "between 1 4 X?", "numlist 1 4 List?", "gcd 84 30 G?",
      "isort [3,1,2,1] Sorted?", "msort [3,1,2] Sorted?",
      "permutation [1,2,3] Result?"
    ] $ \text -> compareText program text >> pure ()

prop_clp_tables_dynamic_and_complete_metadata :: Property
prop_clp_tables_dynamic_and_complete_metadata = unit $ do
  program <- load $ unlines
    [ "<- notable.", "step X Y <- Y #= X + 1.",
      "pick : table nondet (int: <=>).", "pick X <- X #> 1.", "pick 1.",
      "path : table.", "path X Y <- path X Z, edge Z Y.",
      "path X Y <- edge X Y.", "edge a b.", "edge b c.",
      "memo : dynamic.", "effect : unsafe.",
      "effect X <- assert (memo X), memo X."
    ]
  forM_
    [ "[X,Y] in 1..3, step X Y, label [X,Y]?",
      "X in 1..3, pick X, label [X]?", "path a Y, path a Again?",
      "[X,Y] in 1..3, X #< Y, findall (pair X Y) (step X Y, label [X,Y]) List, label [X,Y]?",
      "X in 1..3, once (pick X), label [X]?",
      "assert (memo first), assert (memo second), retract (memo X), memo Y?",
      "(effect discarded, fail ; effect kept)?",
      "path a Before, assert (memo kept), X in 1..3, pick X, label [X], memo Saved?"
    ] $ \text -> do
      query <- queryText text
      actual <- compareQuery program query
      compareMetadata actual (Reference.solveQuery program query)

parityAnswersGroup :: Group
parityAnswersGroup = Group "engine parity: answers"
  [ ("generated first-order ordered answers versus both engines", prop_generated_ordered_first_order_answers)
  , ("generated structured heads and body variable sharing", prop_generated_head_sharing_and_body_variables)
  , ("generic control and meta fallback preserve observations", prop_generic_control_and_meta_fallback)
  , ("standard library", prop_stdlib_first_order_execution)
  , ("CLP tables dynamic facts and complete branch metadata", prop_clp_tables_dynamic_and_complete_metadata)
  ]
