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
import Infera (loadSource)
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
  = Answer [(String, Term)] [String]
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
              (Reference.answerResiduals answer)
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
        ] ++ [app "all_different" [list [x, y]] | distinct]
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
          app "minimize" [cost, app "label" [list [x, y]]]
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
      "X in 1..3, minimize X (label [X | Tail])?",
      "X in 1..3, minimize X (label [wrapper X])?",
      "X in 1..3, minimize X (label [X, 0])?",
      "label [X, Y]?",
      "minimize X (label [X, Y])?",
      "X in 1..3, minimize Y (label [X])?",
      "X in 1..3, minimize bad (label [X])?",
      "[X, Y] in 1..3, Cost #= 0, minimize Cost (label [X, Y])?",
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

prop_clpz_sum_model :: Property
prop_clpz_sum_model = withTests 200 . property $ do
  n <- forAll (Gen.int (Range.linear 0 4))
  bounds <- forAll (Gen.list (Range.singleton n) $ do
    lo <- Gen.integral (Range.linear (-2) 2)
    hi <- Gen.integral (Range.linear lo (lo + 3))
    pure (lo, hi))
  tLo <- forAll (Gen.integral (Range.linear (-4) 4))
  tHi <- forAll (Gen.integral (Range.linear tLo (tLo + 5)))
  let xs = [Var i | i <- [0 .. n - 1]]
      total = Var n
      goals =
        [domain (Var i) lo hi | (i, (lo, hi)) <- zip [0 ..] bounds]
        ++ [domain total tLo tHi,
            app "std_native_clpz_sum" [list xs, total],
            app "label" [list (xs ++ [total])]]
      names = [("X" ++ show i, i) | i <- [0 .. n - 1]] ++ [("Total", n)]
      query = Query goals names (n + 1)
      assignments [] = [[]]
      assignments ((lo, hi) : rest) = [v : vs | v <- [lo .. hi], vs <- assignments rest]
      expected = sort
        [map IntLit (vs ++ [s])
        | vs <- assignments bounds, let s = sum vs, s >= tLo && s <= tHi]
  items <- compareQuery emptyProgram query
  noIssues items
  sort (map (values [0 .. n]) (found items)) === expected

prop_clpz_element_model :: Property
prop_clpz_element_model = withTests 200 . property $ do
  n <- forAll (Gen.int (Range.linear 1 4))
  bounds <- forAll (Gen.list (Range.singleton n) $ do
    lo <- Gen.integral (Range.linear 0 3)
    hi <- Gen.integral (Range.linear lo (lo + 2))
    pure (lo, hi))
  iLo <- forAll (Gen.integral (Range.linear 0 (fromIntegral n)))
  iHi <- forAll (Gen.integral (Range.linear iLo (fromIntegral n + 1)))
  vLo <- forAll (Gen.integral (Range.linear 0 3))
  vHi <- forAll (Gen.integral (Range.linear vLo (vLo + 3)))
  let idx = Var 0
      val = Var 1
      xs = [Var (i + 2) | i <- [0 .. n - 1]]
      goals =
        [domain idx iLo iHi, domain val vLo vHi]
        ++ [domain (Var (i + 2)) lo hi | (i, (lo, hi)) <- zip [0 ..] bounds]
        ++ [app "std_native_clpz_element" [idx, list xs, val],
            app "label" [list ([idx, val] ++ xs)]]
      names = [("I", 0), ("V", 1)] ++ [("X" ++ show i, i + 2) | i <- [0 .. n - 1]]
      query = Query goals names (n + 2)
      assignments [] = [[]]
      assignments ((lo, hi) : rest) = [v : vs | v <- [lo .. hi], vs <- assignments rest]
      expected = sort
        [map IntLit (k : v : vs)
        | k <- [max 1 iLo .. min (fromIntegral n) iHi],
          vs <- assignments bounds,
          let v = vs !! fromIntegral (k - 1),
          v >= vLo && v <= vHi]
  items <- compareQuery emptyProgram query
  noIssues items
  sort (map (values [0 .. n + 1]) (found items)) === expected

prop_clpz_cumulative_model :: Property
prop_clpz_cumulative_model = withTests 200 . property $ do
  n <- forAll (Gen.int (Range.linear 1 4))
  specs <- forAll (Gen.list (Range.singleton n) $ do
    lo <- Gen.integral (Range.linear 0 3)
    hi <- Gen.integral (Range.linear lo (lo + 2))
    dur <- Gen.integral (Range.linear 0 3)
    use <- Gen.integral (Range.linear 0 3)
    pure (lo, hi, dur, use))
  limit <- forAll (Gen.integral (Range.linear 0 4))
  let starts = [Var i | i <- [0 .. n - 1]]
      tasks = [app "task" [Var i, IntLit d, IntLit u] | (i, (_, _, d, u)) <- zip [0 ..] specs]
      goals =
        [domain (Var i) lo hi | (i, (lo, hi, _, _)) <- zip [0 ..] specs]
        ++ [app "std_native_clpz_cumulative" [list tasks, IntLit limit],
            app "label" [list starts]]
      names = [("S" ++ show i, i) | i <- [0 .. n - 1]]
      query = Query goals names n
      assignments [] = [[]]
      assignments ((lo, hi, _, _) : rest) = [s : ss | s <- [lo .. hi], ss <- assignments rest]
      ok ss =
        let intervals = [(s, s + d, u) | (s, (_, _, d, u)) <- zip ss specs, d > 0, u > 0]
            points = [t | (a, b, _) <- intervals, t <- [a .. b - 1]]
         in all (\t -> sum [u | (a, b, u) <- intervals, a <= t && t < b] <= limit) points
      expected = sort [map IntLit ss | ss <- assignments specs, ok ss]
  items <- compareQuery emptyProgram query
  noIssues items
  sort (map (values [0 .. n - 1]) (found items)) === expected

prop_clpz_module_and_pruning :: Property
prop_clpz_module_and_pruning = unit $ do
  (prog, _) <- evalIO (loadSource "<- import \"std/clpz\".\n") >>= evalEither
  -- Compulsory-part pruning before labeling: task A in [0..1] dur 3 use 2 has
  -- compulsory part [1..3) of height 2; with limit 2, task B dur 2 use 1 in 0..4
  -- cannot start at 0, 1, or 2 (only 3 or 4).
  items <- compareText prog "A in 0..1, B in 0..4, clpz.cumulative [task A 3 2, task B 2 1] 2?"
  noIssues items
  case found items of
    [st] -> domainOf (Reference.ssStore st) 1 === Just (Domain (Fin 3) (Fin 4) mempty)
    other -> annotateShow (length other) >> failure
  -- Element pruning before labeling: I in 1..4 with [10, 20, 30, 40] and V in 15..25
  -- immediately fixes I = 2 and V = 20.
  elItems <- compareText prog "I in 1..4, V in 15..25, clpz.element I [10, 20, 30, 40] V?"
  noIssues elItems
  map (values [0, 1]) (found elItems) === [[IntLit 2, IntLit 20]]
  -- Module re-exports, failure cases, and errors match across engines.
  forM_
    [ "[X, Y, Z] in 1..3, clpz.all_different [X, Y, Z], clpz.sum [X, Y, Z] 6, label [X, Y, Z]?",
      "clpz.element I [] V?",
      "clpz.sum [1, a] S?",
      "clpz.cumulative [not_a_task 0 1 1] 1?",
      "clpz.element I [1 | Tail] V?"
    ] $ \source -> compareText prog source >> pure ()

parityCLPGroup :: Group
parityCLPGroup = Group "engine parity: clp"
  [ ("bounded_reification_abs_and_distinct", prop_bounded_reification_abs_and_distinct)
  , ("bounded_branch_and_bound_model", prop_bounded_branch_and_bound_model)
  , ("aliases_domains_and_clause_retries", prop_aliases_domains_and_clause_retries)
  , ("nested_subsearch_complete_store", prop_nested_subsearch_complete_store)
  , ("labeling_quirks_and_errors", prop_labeling_quirks_and_errors)
  , ("large_integer_and_holey_domain", prop_large_integer_and_holey_domain)
  , ("clpz_sum_model", prop_clpz_sum_model)
  , ("clpz_element_model", prop_clpz_element_model)
  , ("clpz_cumulative_model", prop_clpz_cumulative_model)
  , ("clpz_module_and_pruning", prop_clpz_module_and_pruning)
  ]
