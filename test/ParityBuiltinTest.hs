{-# LANGUAGE OverloadedStrings #-}

-- Finite builtin iterators never recursively call the reference resolver.
-- Test their full persistent transactions independently, then exercise those
-- transactions with native choices, CLP wakeups and opaque scopes.
module ParityBuiltinTest (parityBuiltinGroup) where

import Control.Monad (forM_)
import qualified Data.Map.Strict as Map
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Infera.CLP (stSubst)
import qualified Infera.Engine.Reference as Reference
import Infera.Error (PredKey)
import qualified Infera.Core as Core
import Infera.Program (Program, buildProgram)
import Infera.Syntax
import Infera.Unify (canonicalize, deepWalk, emptySubst)

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

emptyProgram :: Program
emptyProgram = buildProgram []

data Event
  = Answer [(String, Term)] [String] [Reference.OutputEvent] (Map.Map PredKey [(Term, Int)])
  | Error String | Exhausted | Cut Int | Incomplete Term
  deriving (Eq, Show)

observe :: Query -> Reference.Search -> [Event]
observe query = map event
  where
    event item = case item of
      Reference.Found state ->
        let answer = Reference.projectAnswer query state
            bindings = Reference.answerBindings answer
            roots = Compound "$builtin_roots" (map (Var . snd) (queryNames query) ++ map snd bindings)
            canonical = case fst (canonicalize emptySubst roots) of
              Compound _ values -> drop (length (queryNames query)) values
              _ -> error "canonicalization changed a compound"
         in Answer (zip (map fst bindings) canonical) (Reference.answerResiduals answer)
              (Reference.answerOutput answer) (Reference.ssDynamic state)
      Reference.BranchError err -> Error (show err)
      Reference.BranchExhausted -> Exhausted
      Reference.CutMarker owner -> Cut owner
      Reference.ConsumedIncomplete key -> Incomplete key

compareQuery :: Program -> Query -> PropertyT IO Reference.Search
compareQuery program query = do
  let actual = Core.solveQuery program query
  observe query actual === observe query (Reference.solveQuery program query)
  pure actual

compareText :: Program -> String -> PropertyT IO Reference.Search
compareText program source = do
  annotate source
  query <- evalEither (parseQuery source)
  compareQuery program query

prop_generated_split_answers_independent_model :: Property
prop_generated_split_answers_independent_model = withTests 300 . property $ do
  text <- forAll (Gen.string (Range.linear 0 12) (Gen.element ['a', 'b', '\x03bb']))
  let query = Query [Compound "str_concat" [Var 0, Var 1, StrLit text]] [("Left", 0), ("Right", 1)] 2
  actual <- compareQuery emptyProgram query
  [ [deepWalk (stSubst (Reference.ssStore state)) (Var variable) | variable <- [0, 1]]
    | Reference.Found state <- actual ] ===
      [[StrLit prefix, StrLit suffix] | index <- [0 .. length text], let (prefix, suffix) = splitAt index text]

prop_output_dcg_and_backtracking :: Property
prop_output_dcg_and_backtracking = unit $ do
  program <- evalEither . Reference.loadProgramText $ unlines
    [ "render : unsafe.",
      "render -> wr (1 + 2), sp, padl abc 5, sp, padr xyz 5, nl, fmt \"~a:~d:~s:~~:~n\" [name, 4, \"ok\"].",
      "effect : unsafe.",
      "effect X <- (write discarded, X = bad, fail ; writeln kept, X = good)."
    ]
  forM_
    [ "emit render?",
      "phrase render Text?",
      "effect X?",
      "findall (pair A B) (str_concat A B \"abc\", write A) Answers?",
      "once (str_concat A B \"abc\"), write B?",
      "not (str_concat A B \"abc\", write A, fail), write kept?",
      "(str_concat A B \"abc\", A = \"a\" -> write B ; write missing)?",
      "phrase (seq Prefix) [a, b], write Prefix?"
    ] $ \source -> compareText program source >> pure ()

prop_dynamic_facts_choices_freshness_and_rollback :: Property
prop_dynamic_facts_choices_freshness_and_rollback = unit $ do
  program <- evalEither . Reference.loadProgramText $ unlines
    [ "memo : dynamic.",
      "other : dynamic.",
      "effect : unsafe.",
      "effect X <- assert (memo kept), memo X."
    ]
  forM_
    [ "assert (memo first), assert (memo second), memo X?",
      "assert (memo first), assert (memo second), retract (memo X), memo Y?",
      "assert (memo first), assert (memo second), retractall (memo first), memo X?",
      "assert (memo (pair X X)), memo (pair A B), A = done, memo (pair C D), C = next?",
      "(assert (memo discarded), fail ; memo X)?",
      "(assert (memo first), memo X ; assert (memo second), memo X)?",
      "assert (memo first), once (retract (memo X)), not (memo Y)?",
      "assert (memo first), findall X (retract (memo X)) Removed, memo Remaining?",
      "assert (memo first), assert (memo second), findall X (memo X) Answers?",
      "assert (memo first), not (retract (memo X), fail), memo Remaining?",
      "assert (memo first), (retract (memo X) -> memo Remaining ; true)?",
      "effect X?",
      "assert (unknown value)?",
      "assert 1?",
      "retract 1?",
      "retractall 1?"
    ] $ \source -> compareText program source >> pure ()

parityBuiltinGroup :: Group
parityBuiltinGroup = Group "engine parity: builtin"
  [ ("generated_split_answers_independent_model", prop_generated_split_answers_independent_model)
  , ("output_dcg_and_backtracking", prop_output_dcg_and_backtracking)
  , ("dynamic_facts_choices_freshness_and_rollback", prop_dynamic_facts_choices_freshness_and_rollback)
  ]
