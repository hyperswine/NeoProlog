{-# LANGUAGE OverloadedStrings #-}
-- | Ordered parity of the core engine with the reference engine on
-- the checked-in parity programs: every inline query must produce the same
-- rendered answers, output, distinct errors and exhaustion flag, up to
-- renaming of the variables inside each answer.
module CoreTest (coreGroup) where

import Control.Monad (forM_, unless)
import Data.String (fromString)
import Hedgehog
import Infera hiding (solveQuery)
import qualified Infera.Core as Core
import Infera.Engine.Alpha (alphaText)
import qualified Infera.Engine.Reference as Reference

parityFiles :: [FilePath]
parityFiles = ["test/core/parity-called-goals.infera", "test/core/parity-toolkit.infera", "examples/meta_vanilla.infera", "examples/meta_cost.infera","test/core/parity-basic.infera", "test/core/parity-edge.infera", "test/core/parity-tabling.infera", "test/core/parity-dynamic.infera", "test/core/parity-minimize.infera", "test/core/parity-clp.infera", "test/core/parity-contracts.infera", "test/core/parity-structures.infera",
  "test/core/parity-decisions.infera", "test/core/parity-delta.infera", "test/core/parity-liveness.infera", "test/core/parity-native-clp.infera", "test/core/parity-mutable-clp.infera", "test/core/parity-slots.infera", "test/core/parity-arith.infera", "test/core/parity-reclaim.infera", "test/core/parity-jit.infera", "test/core/parity-shallow.infera", "test/core/parity-write.infera", "test/core/parity-scan.infera", "test/core/parity-filter.infera", "test/core/parity-exclusive.infera", "test/core/parity-clause.infera",
  "examples/sudoku4.infera", "examples/river_crossing.infera", "examples/job_shop.infera",
  "examples/route_planning.infera", "examples/supply_packing.infera"]

data Observed = Observed [String] [String] Bool deriving (Eq, Show)

observe :: Query -> Search -> Observed
observe query items =
  let summary = summarizeSearch query items
   in Observed
        [alphaText (showAnswer a) | a <- summaryAnswers summary]
        (map (alphaText . showSolveError) (summaryErrors summary))
        (summaryExhausted summary)

prop_parity :: FilePath -> Property
prop_parity file = withTests 1 . property $ do
  loaded <- evalIO (loadFile file)
  case loaded of
    Left err -> annotate err >> failure
    Right (program, queries) -> do
      unless (not (null queries)) $ annotate "no queries" >> failure
      forM_ queries $ \query -> do
        let shown = unwords (map show (queryGoals query))
        annotate shown
        let expected = observe query (Reference.solveQuery program query)
        observe query (Core.solveQuery program query) === expected
        -- Collect at nearly every call: relocation must be invisible.
        observe query (Core.solveQueryWith 1 program query) === expected

-- | Dynamic predicates, constraints, delayed disequality, and attributed
-- variables (including dynamic calls) all run natively on the core engine.
prop_fallback :: Property
prop_fallback = withTests 1 . property $ do
  let source = unlines ["<- notable.", "p : dynamic.", "q X <- X = 1."]
  program <- either (\e -> annotate e >> failure) pure (loadProgramText source)
  query <- either (\e -> annotate e >> failure) pure (parseQuery "q Y, Z in 1 .. 3, p X?")
  Core.coreSupports program query === Nothing
  observe query (Core.solveQuery program query) === observe query (Reference.solveQuery program query)
  let constrained = unlines ["<- notable.", "r X Y <- X != Y, X = 1, Y = 2."]
  program' <- either (\e -> annotate e >> failure) pure (loadProgramText constrained)
  query' <- either (\e -> annotate e >> failure) pure (parseQuery "r A B?")
  Core.coreSupports program' query' === Nothing
  observe query' (Core.solveQuery program' query') === observe query' (Reference.solveQuery program' query')
  outcome <- evalIO (Core.coreOutcome program' query')
  outcome === Right 1
  attributed <- either (\e -> annotate e >> failure) pure (loadProgramText (unlines
    ["<- notable.", "q 1.", "q X <- str_atom \"put_attr\" Put, call Put A m 7, str_atom \"get_attr\" Get, call Get A m X."]))
  query'' <- either (\e -> annotate e >> failure) pure (parseQuery "q X?")
  Core.coreSupports attributed query'' === Nothing
  coreRes <- evalIO (Core.coreOutcome attributed query'')
  coreRes === Right 2
  observe query'' (Core.solveQuery attributed query'') === observe query'' (Reference.solveQuery attributed query'')

-- The expected sum is independent of both evaluators, and collection is exercised.
prop_large_declared_tail :: Property
prop_large_declared_tail = withTests 1 . property $ do
  loaded <- evalIO (loadFile "test/core/parity-contracts.infera")
  (program, _) <- either (\e -> annotate e >> failure) pure loaded
  query <- either (\e -> annotate e >> failure) pure (parseQuery "count 50000 0 R?")
  let expected = Observed ["R = 1250025000"] [] False
  observe query (Core.solveQuery program query) === expected
  observe query (Core.solveQueryWith 256 program query) === expected
  outcome <- evalIO (Core.coreOutcome program query)
  outcome === Right 1

-- Thousands of native kernel calls each bind a variable older than the
-- choice point, so the trail fills past its initial 4096 entries between
-- collections. A binding left in place without a trail entry would survive
-- the backtrack and show up as a bound variable. Answers are fixed, so only
-- the core engine runs (the reference engine is quadratic on this program).
prop_trail_fills_under_kernels :: Property
prop_trail_fills_under_kernels = withTests 1 . property $ do
  loaded <- evalIO (loadFile "test/core/parity-jit.infera")
  (program, _) <- either (\e -> annotate e >> failure) pure loaded
  forM_ [("bound_then_undone 6000 F?", "F = 6000"), ("bound_sum 6000 S?", "S = 36000")] $ \(text, answer) -> do
    query <- either (\e -> annotate e >> failure) pure (parseQuery text)
    let expected = Observed [answer] [] False
    forM_ [Core.solveQuery program query, Core.solveQueryWith 1 program query] $ \items ->
      observe query items === expected

-- A wide structure grows the unboxed mark stack beyond its initial size.
-- Repeated temporary structures then grow and reuse the collection scratch
-- arrays; stale forwarding entries must not resurrect an earlier graph.
prop_collection_workspace :: Property
prop_collection_workspace = withTests 1 . property $ do
  program <- either (\e -> annotate e >> failure) pure (loadProgramText "<- notable. touch X.")
  let wide n = Compound "wide" (replicate n (IntLit 7))
      query = Query [Compound "touch" [wide n] | n <- 6000 : replicate 16 25000] [] 0
      expected = observe query (Reference.solveQuery program query)
  observe query (Core.solveQueryWith 1 program query) === expected
  outcome <- evalIO (Core.coreOutcome program query)
  outcome === Right 1

-- | Stage 4 & Stage 5: Core attributed variables (including under forced GC),
-- copy_term vs copy_term_nat, residual goals, and unified CLP(Z) read-only
-- clpz attribute + coalesced domain_hook.
prop_attributes_core_gc_and_stage5 :: Property
prop_attributes_core_gc_and_stage5 = withTests 1 . property $ do
  let source = unlines
        [ "<- notable.",
          "m.attr_unify_hook Expected Val <- var Val, put_attr Val m Expected.",
          "m.attr_unify_hook Expected Val <- nonvar Val, Expected = Val.",
          "m.attribute_goals V [tagged V X | T] T <- get_attr V m X.",
          "m.domain_hook (tag _) V <- get_attr V clpz (range Lo Hi), Lo >= 3, put_attr V m (seen Lo Hi).",
          "t_hook R <- put_attr X m 42, (X = 41 ; X = 42), R = X.",
          "t_merge R <- put_attr X m 7, Y = X, R = Y, get_attr R m 7.",
          "t_copy A B <- put_attr X m 9, copy_term X Y, copy_term_nat X Z, (get_attr Y m A ; A = none), (get_attr Z m B ; B = none).",
          "t_resid X <- put_attr X m 5.",
          "t_clpz_get D <- X in 1 .. 5, get_attr X clpz D.",
          "t_clpz_goals G <- X in 2 .. 7, clpz.attribute_goals X G [].",
          "t_domain_hook A <- X in 1 .. 10, put_attr X m (tag init), X #>= 4, get_attr X m A.",
          "t_put_clpz <- put_attr X clpz foo.",
          "t_del_clpz <- del_attr X clpz."
        ]
  program <- either (\e -> annotate e >> failure) pure (loadProgramText source)
  forM_
    [ "t_hook R?",
      "t_merge R?",
      "t_copy A B?",
      "t_resid X?",
      "t_clpz_get D?",
      "t_clpz_goals G?",
      "t_domain_hook A?",
      "t_put_clpz?",
      "t_del_clpz?"
    ] $ \qtext -> do
      query <- either (\e -> annotate e >> failure) pure (parseQuery qtext)
      let expected = observe query (Reference.solveQuery program query)
      observe query (Core.solveQuery program query) === expected
      observe query (Core.solveQueryWith 1 program query) === expected

coreGroup :: Group
coreGroup = Group "core engine"
  ([(fromString ("parity_" ++ file), prop_parity file) | file <- parityFiles]
    ++ [("fallback", prop_fallback), ("large_declared_tail", prop_large_declared_tail),
        ("trail_fills_under_kernels", prop_trail_fills_under_kernels),
        ("collection_workspace", prop_collection_workspace),
        ("attributes_core_gc_and_stage5", prop_attributes_core_gc_and_stage5)])
