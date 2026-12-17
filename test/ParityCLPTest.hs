{-# LANGUAGE OverloadedStrings #-}

-- Native CLP keeps one complete persistent store beside its reversible heap.
-- Compare both the public ordered stream and independent finite models; direct
-- backend tests also inspect all scheduler metadata after every transaction.
module ParityCLPTest (parityCLPGroup) where

import Control.Monad (forM_)
import Control.Monad.ST (ST, runST)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import Data.List (sort)
import GHC.Float (castDoubleToWord64)
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Infera.CLP
import qualified Infera.Engine.Reference as Reference
import Infera.Error
import qualified Infera.Core as Core
import Infera.Program (Program, buildProgram)
import Infera.Syntax
import Infera.Unify (canonicalize, deepWalk, emptySubst)

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

canonical :: Query -> [Term] -> [Term]
canonical query terms = case fst (canonicalize emptySubst combined) of
  Compound _ roots -> drop (length names) roots
  _ -> error "canonicalization changed the root constructor"
  where
    names = map (Var . snd) (queryNames query)
    combined = Compound "$clp_observations" (names ++ terms)

canonicalError :: Query -> SolveError -> SolveError
canonicalError query err = case err of
  InstantiationError t -> InstantiationError (norm t)
  ExpectedInteger t -> ExpectedInteger (norm t)
  ExpectedNumber t -> ExpectedNumber (norm t)
  ModeError key i t -> ModeError key i (norm t)
  OutputModeError key i t -> OutputModeError key i (norm t)
  SortError key i sortName t -> SortError key i sortName (norm t)
  CLPTypeError t -> CLPTypeError (norm t)
  UnboundedDomain t -> UnboundedDomain (norm t)
  TypeError description t -> TypeError description (norm t)
  other -> other
  where
    norm t = case canonical query [t] of
      [result] -> result
      _ -> error "canonicalization changed the number of roots"

data Event
  = Answer [(String, Term)] [String] [Reference.OutputEvent]
  | Exhausted | Error SolveError | Marker Int | Incomplete Term
  deriving (Eq, Show)

observe :: Query -> Reference.Search -> [Event]
observe query = map event
  where
    event item = case item of
      Reference.Found state ->
        let answer = Reference.projectAnswer query state
            bindings = Reference.answerBindings answer
         in Answer (zip (map fst bindings) (canonical query (map snd bindings)))
              (Reference.answerResiduals answer) (Reference.answerOutput answer)
      Reference.BranchExhausted -> Exhausted
      Reference.BranchError err -> Error (canonicalError query err)
      Reference.CutMarker owner -> Marker owner
      Reference.ConsumedIncomplete key -> Incomplete (fst (canonicalize emptySubst key))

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

emptyProgram :: Program
emptyProgram = buildProgram []

found :: Reference.Search -> [Reference.SolverState]
found items = [state | Reference.Found state <- items]

values :: [VarId] -> Reference.SolverState -> [Term]
values variables state = map (deepWalk (stSubst (Reference.ssStore state)) . Var) variables

noIssues :: Reference.Search -> PropertyT IO ()
noIssues items = do
  [err | Reference.BranchError err <- items] === []
  [() | Reference.BranchExhausted <- items] === []

app :: String -> [Term] -> Term
app = Compound

list :: [Term] -> Term
list xs = mkList xs Nothing

domain :: Term -> Integer -> Integer -> Term
domain term lo hi = app "in" [term, app "range" [IntLit lo, IntLit hi]]

-- This model evaluates integer arithmetic directly, never the CLP solver.
prop_bounded_reification_abs_and_distinct :: Property
prop_bounded_reification_abs_and_distinct = withTests 300 . property $ do
  lo <- forAll (Gen.integral (Range.linear (-3) 0))
  hi <- forAll (Gen.integral (Range.linear 0 3))
  hole <- forAll (Gen.integral (Range.linear (-3) 3))
  cap <- forAll (Gen.integral (Range.linear 0 5))
  distinct <- forAll Gen.bool
  let x = Var 0; y = Var 1; truth = Var 2; distance = Var 3
      goals =
        [ domain (list [x, y]) lo hi,
          app "fd_ne" [x, IntLit hole],
          app "reify" [app "fd_lt" [x, y], truth],
          app "int_eq" [distance, app "abs" [app "minus" [x, y]]],
          app "fd_le" [distance, IntLit cap]
        ] ++ [app "all_distinct" [list [x, y]] | distinct]
          ++ [app "label" [list [x, y, truth, distance]]]
      query = Query goals [("X", 0), ("Y", 1), ("B", 2), ("D", 3)] 4
      expected = sort
        [map IntLit [a, b, if a < b then 1 else 0, abs (a - b)]
        | a <- [lo .. hi], b <- [lo .. hi], a /= hole,
          not distinct || a /= b, abs (a - b) <= cap]
  items <- compareQuery emptyProgram query
  noIssues items
  sort (map (values [0, 1, 2, 3]) (found items)) === expected

prop_bounded_branch_and_bound_model :: Property
prop_bounded_branch_and_bound_model = withTests 300 . property $ do
  lo <- forAll (Gen.integral (Range.linear (-3) 0))
  hi <- forAll (Gen.integral (Range.linear 0 3))
  hole <- forAll (Gen.integral (Range.linear (-3) 3))
  factor <- forAll (Gen.integral (Range.linear (-2) 2))
  limit <- forAll (Gen.integral (Range.linear (-4) 4))
  let x = Var 0; y = Var 1; cost = Var 2
      goals =
        [ domain (list [x, y]) lo hi,
          app "fd_ne" [x, IntLit hole],
          app "fd_lt" [x, y],
          app "fd_le" [app "plus" [x, y], IntLit limit],
          app "int_eq" [cost, app "plus"
            [app "abs" [app "minus" [x, y]], app "mul" [IntLit factor, x]]],
          app "labeling" [list [app "min" [cost]], list [x, y]]
        ]
      query = Query goals [("X", 0), ("Y", 1), ("Cost", 2)] 3
      solutions = [(a, b, abs (a - b) + factor * a)
        | a <- [lo .. hi], b <- [lo .. hi], a /= hole, a < b, a + b <= limit]
  items <- compareQuery emptyProgram query
  noIssues items
  case (solutions, map (values [0, 1, 2]) (found items)) of
    ([], []) -> success
    (_ : _, [[IntLit a, IntLit b, IntLit score]]) -> do
      assert ((a, b, score) `elem` solutions)
      score === minimum [n | (_, _, n) <- solutions]
    other -> annotateShow other >> failure

prop_aliases_domains_and_clause_retries :: Property
prop_aliases_domains_and_clause_retries = unit $ do
  program <- evalEither . Reference.loadProgramText $ unlines
    [ "choose (pair X X) rejected.",
      "choose (pair X Y) accepted.",
      "typed : unsafe.",
      "typed X <- X = 1, X = bad.",
      "typed 2.",
      "hidden _ X.",
      "fresh X."
    ]
  forM_
    [ "X = Y, Y in 1..4, Y #!= 2, X #> 1?",
      "Y in 1..4, Y #!= 2, X = Y, X #> 1?",
      "[X, Y] in 1..3, X #!= Y, choose (pair X Y) Result, label [X, Y]?",
      "X in 1..3, typed X?",
      "X in 1..3, ((pair Y X) = (pair 7 bad) ; Y = 8), label [X]?",
      "findall X (hidden ignored X) L, fresh Y, L = [Y], Y in 1..3?",
      "findall X (hidden ignored X) L, fresh Y, L = [Y], Y in 1..3, label [Y]?"
    ] $ \source -> compareText program source >> pure ()

prop_nested_subsearch_complete_store :: Property
prop_nested_subsearch_complete_store = unit $ do
  forM_
    [ "[X, Y] in 1..3, X #< Y, once (X = 1 ; X = 2), label [X, Y]?",
      "[X, Y] in 1..3, X #< Y, not (X = 2, Y = 1), label [X, Y]?",
      "[X, Y] in 1..3, X #< Y, ((X = 2, Y = 1) -> fail ; true), label [X, Y]?",
      "[X, Y] in 1..3, X #< Y, (X = 2 -> true ; X = 1), label [X, Y]?",
      "[X, Y] in 1..3, X #< Y, findall (pair X Y) (label [X, Y]) L, label [X, Y]?",
      "[X, Y] in 1..3, reify (X #< Y) B, findall B (label [X, Y, B]) L, B = 0, label [X, Y]?",
      "X in 1..3, once ((X = bad ; X = 2)), label [X]?",
      "X in 1..3, not ((X = bad ; X = 2)), label [X]?",
      "X in 1..3, ((X = bad ; X = 2) -> write X ; write no), label [X]?",
      "X in 1..3, findall X ((X = bad ; label [X])) L?"
    ] $ \source -> compareText emptyProgram source >> pure ()

prop_labeling_quirks_and_errors :: Property
prop_labeling_quirks_and_errors = unit $ do
  forM_
    [ "X in 1..3, label [X | Tail]?",
      "X in 1..3, label [wrapper X, ignored]?",
      "X in 1..3, labeling [min X] [X | Tail]?",
      "X in 1..3, labeling [min X] [wrapper X]?",
      "X in 1..3, labeling [min X] [X, 0]?",
      "label [X, Y]?",
      "labeling [min X] [X, Y]?",
      "X in 1..3, labeling [min Y] [X]?",
      "X in 1..3, labeling [min bad] [X]?",
      "X in 1..3, labeling [wrong X] [X]?",
      "[X, Y] in 1..3, Cost #= 0, labeling [min Cost] [X, Y]?",
      "X in 1..3, all_different [X | Tail]?",
      "X in 1..3, reify Unknown B?",
      "X in 1..3, reify (X #< 2) bad?",
      "X in 1..3, X in bad?"
    ] $ \source -> compareText emptyProgram source >> pure ()

prop_large_integer_and_holey_domain :: Property
prop_large_integer_and_holey_domain = unit $ do
  let huge = 10 ^ (80 :: Int)
      x = Var 0; y = Var 1; truth = Var 2
      query = Query
        [ domain x huge (huge + 3), app "fd_ne" [x, IntLit (huge + 1)],
          app "int_eq" [y, app "minus" [x, IntLit huge]],
          app "reify" [app "fd_gt" [y, IntLit 1], truth],
          app "label" [list [x, y, truth]]
        ] [("X", 0), ("Y", 1), ("B", 2)] 3
  items <- compareQuery emptyProgram query
  noIssues items
  sort (map (values [0, 1, 2]) (found items)) ===
    [map IntLit [huge, 0, 0], map IntLit [huge + 2, 2, 1], map IntLit [huge + 3, 3, 1]]

parityCLPGroup :: Group
parityCLPGroup = Group "engine parity: clp"
  [ ("bounded_reification_abs_and_distinct", prop_bounded_reification_abs_and_distinct)
  , ("bounded_branch_and_bound_model", prop_bounded_branch_and_bound_model)
  , ("aliases_domains_and_clause_retries", prop_aliases_domains_and_clause_retries)
  , ("nested_subsearch_complete_store", prop_nested_subsearch_complete_store)
  , ("labeling_quirks_and_errors", prop_labeling_quirks_and_errors)
  , ("large_integer_and_holey_domain", prop_large_integer_and_holey_domain)
  ]
