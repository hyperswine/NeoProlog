{-# LANGUAGE OverloadedStrings #-}

-- Native variant tables retain the reference's ordered observations, not
-- only their answer sets. Graph closure supplies an independent answer oracle.
module ParityTableTest (parityTableGroup) where

import Control.Monad (forM_)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.List (sort)
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import qualified Infera.Engine.Reference as Reference
import Infera.Error
import qualified Infera.Core as Core
import Infera.Program
import Infera.Syntax
import Infera.Unify (canonicalize, emptySubst)

data Event
  = Answer [(String, Term)] [String] [Reference.OutputEvent] (Map.Map PredKey [(Term, Int)])
  | Exhausted
  | Error SolveError
  | Cut Int
  | Incomplete Term
  deriving (Eq, Show)

canonical :: Query -> [Term] -> [Term]
canonical query terms = case fst (canonicalize emptySubst combined) of
  Compound _ roots -> drop (length names) roots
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

observe :: Query -> Reference.Search -> [Event]
observe query = map event
  where
    event item = case item of
      Reference.Found state ->
        let answer = Reference.projectAnswer query state
            bindings = Reference.answerBindings answer
         in Answer (zip (map fst bindings) (canonical query (map snd bindings)))
              (Reference.answerResiduals answer) (Reference.answerOutput answer)
              (Reference.ssDynamic state)
      Reference.BranchExhausted -> Exhausted
      Reference.BranchError problem -> Error (normalizeError query problem)
      Reference.CutMarker owner -> Cut owner
      Reference.ConsumedIncomplete key -> Incomplete (fst (canonicalize emptySubst key))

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

compareText :: String -> String -> PropertyT IO Reference.Search
compareText source text = load source >>= \program -> queryText text >>= compareQuery program

node :: Int -> String
node value = "n" ++ show value

closure :: [(Int, Int)] -> Int -> [Term]
closure edges start = map (Atom . node) . Set.toAscList $
  settle (Set.fromList [b | (a, b) <- edges, a == start])
  where
    settle reached =
      let next = Set.union reached (Set.fromList [b | (a, b) <- edges, Set.member a reached])
       in if next == reached then reached else settle next

prop_generated_graph_tables :: Property
prop_generated_graph_tables = withTests 200 . property $ do
  size <- forAll (Gen.int (Range.linear 1 6))
  edges <- forAll (Gen.subsequence [(a, b) | a <- [0 .. size - 1], b <- [0 .. size - 1]])
  start <- forAll (Gen.int (Range.linear 0 (size - 1)))
  recursiveFirst <- forAll Gen.bool
  duplicateFacts <- forAll Gen.bool
  indexed <- forAll Gen.bool
  let recursive = "path X Y <- path X Z, edge Z Y."
      base = "path X Y <- edge X Y."
      facts = ["edge " ++ node a ++ " " ++ node b ++ "." | (a, b) <- edges]
      source = unlines $
        [if indexed then "<- index." else "<- noindex.", "edge _ _ <- fail."]
        ++ facts ++ [fact | duplicateFacts, fact <- facts]
        ++ if recursiveFirst then [recursive, base] else [base, recursive]
  classify "indexed" indexed
  classify "duplicate edge facts" duplicateFacts
  program <- load source
  query <- queryText ("path " ++ node start ++ " Target?")
  actual <- compareQuery program query
  let summary = Reference.summarizeSearch query actual
      answers = [term | answer <- Reference.summaryAnswers summary,
                        Just term <- [lookup "Target" (Reference.answerBindings answer)]]
  sort answers === sort (closure edges start)
  Reference.summaryErrors summary === []
  Reference.summaryExhausted summary === False

prop_mutual_nonlinear_variants :: Property
prop_mutual_nonlinear_variants = unit $ forM_
  [ ("p X <- q X.\nq X <- p X.\np first.\nq second.", "p Result?"),
    ("path X Y <- path X Z, path Z Y.\npath a b.\npath b c.\npath c a.", "path a Result?"),
    ("path X Y <- edge X Z, path Z Y.\npath X Y <- edge X Y.\nedge a b.\nedge b c.", "path a Result?"),
    ("p X <- p Y, rel Y X.\np a.\nrel a b.\nrel b c.\nrel c a.", "p Result?"),
    ("path X Y <- path X Z, red Z Y.\npath X Y <- red X Y.\npath X Y <- path X Z, blue Z Y.\npath X Y <- blue X Y.\nred a b.\nblue b c.", "path From To?")
  ] $ \(source, text) -> do
    _ <- compareText source text
    pure ()

prop_open_answers_and_cached_aliases :: Property
prop_open_answers_and_cached_aliases = unit $ do
  let source = unlines
        ["p Pair Y <- p Pair Z, step Z Y.", "p (pair a a) first.",
         "p (pair X X) open.", "step first second.", "step open shared.",
         "step second third."]
  forM_
    [ "p (pair X X) Result?", "p (pair X Y) Result?",
      "Pair = pair X Y, X = Y, p Pair Result?",
      "p (pair a X) Result, p (pair a X) Again?",
      "findall (pair X Result) (p (pair X X) Result) Answers?"
    ] $ \text -> do
      _ <- compareText source text
      pure ()

prop_contracts_not_applied_twice :: Property
prop_contracts_not_applied_twice = unit $ forM_
  [ ("p : table semidet (atom: <=>).\np X <- p X.\np first.\np second.", "p Result?"),
    ("p : table det (atom: =>).\np X <- p X.", "p Result?"),
    ("p : table multi (atom: =>).\np X <- p X.\np first.\np second.", "p Result?"),
    ("p : table nondet (int: =>).\np X <- p X.\np bad.", "p Result?"),
    ("p : table nondet (atom: <=).\np X <- p X.\np first.", "p Result?"),
    ("p : table nondet (any: =>).\np X <- p X.\np X.", "p Result?")
  ] $ \(source, text) -> do
    _ <- compareText source text
    pure ()

prop_effect_errors_cuts_and_output :: Property
prop_effect_errors_cuts_and_output = unit $ forM_
  [ ("p X <- p X.\np answer.\np X <- missing X.", "p Result?"),
    ("p : table unsafe.\np X <- p Y, X = Y.\np answer <- write seen.", "p Result?"),
    ("p : table unsafe.\np X <- p Y, !, X = Y.\np first.\np second.", "p Result?"),
    ("p : table unsafe.\np X <- p X.\np a <- write a.\np a <- write duplicate.\np b <- write b.", "p Result?"),
    ("p X <- p X.\np first.\np second.", "p Result, (Result = first -> ! ; true)?"),
    ("p X <- p X.\np first.\np second.", "once (p Result), Result = second?")
  ] $ \(source, text) -> do
    _ <- compareText source text
    pure ()

prop_scopes_restore_tables_and_dynamic_state :: Property
prop_scopes_restore_tables_and_dynamic_state = unit $ do
  let source = "fact : dynamic.\np X <- q X.\nq X <- p X.\nq seed."
  forM_
    [ "call (p X)?", "once (p X)?", "not (p X)?",
      "(p X -> X = seed ; X = otherwise)?", "findall X (call (p X)) List?",
      "not (assert (fact child), p X, write child, fail), fact Y?",
      "findall X (assert (fact child), p X, write child) List, (fact Y ; Y = absent)?",
      "once (assert (fact child), p X, write child), fact Y?",
      "call (assert (fact child), p X, write child), fact Y?",
      "((assert (fact child), p X, write child) -> fact Y ; fail)?",
      "(assert (fact branch), p X, fail ; p X, (fact Y ; Y = absent))?"
    ] $ \text -> do
      _ <- compareText source text
      pure ()

parityTableGroup :: Group
parityTableGroup = Group "engine parity: table"
  [ ("generated ordered graph tables versus reference and closure", prop_generated_graph_tables)
  , ("mutual nonlinear and different-variant fixedpoints", prop_mutual_nonlinear_variants)
  , ("canonical open answers and cached aliases", prop_open_answers_and_cached_aliases)
  , ("table contracts apply once at the native activation", prop_contracts_not_applied_twice)
  , ("table effects errors cuts and ordered output", prop_effect_errors_cuts_and_output)
  , ("opaque scopes restore tables and dynamic state", prop_scopes_restore_tables_and_dynamic_state)
  ]
