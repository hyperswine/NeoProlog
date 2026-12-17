{-# LANGUAGE OverloadedStrings #-}
-- | Ordered parity of the core engine with the reference and the machine on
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
import qualified Infera.Machine.Control as Machine

parityFiles :: [FilePath]
parityFiles = ["test/core/parity-toolkit.infera", "examples/meta_vanilla.infera", "examples/meta_cost.infera","test/core/parity-basic.infera", "test/core/parity-edge.infera", "test/core/parity-tabling.infera", "test/core/parity-dynamic.infera", "test/core/parity-minimize.infera", "test/core/parity-clp.infera", "test/core/parity-contracts.infera", "test/core/parity-structures.infera",
  "test/core/parity-decisions.infera", "test/core/parity-delta.infera", "test/core/parity-liveness.infera", "test/core/parity-native-clp.infera", "test/core/parity-mutable-clp.infera", "test/core/parity-slots.infera", "test/core/parity-arith.infera", "test/core/parity-reclaim.infera", "test/core/parity-jit.infera", "test/core/parity-shallow.infera", "test/core/parity-write.infera", "test/core/parity-scan.infera", "test/core/parity-filter.infera", "test/core/parity-exclusive.infera", "test/core/parity-clause.infera",
  "examples/sudoku4.infera", "examples/river_crossing.infera", "examples/job_shop.infera",
  "examples/route_planning.infera", "examples/supply_packing.infera"]

data Observed = Observed [String] [String] Bool deriving (Eq, Show)

observe :: Query -> Search -> Observed
observe query items =
  let summary = summarizeSearch query items
   in Observed
        [alphaText (showAnswer a ++ outputOf a) | a <- summaryAnswers summary]
        (map (alphaText . showSolveError) (summaryErrors summary))
        (summaryExhausted summary)
  where
    outputOf a = case answerOutput a of
      [] -> ""
      events -> " | output: " ++ show (concatMap renderOutputEvent (reverse events))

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
        case Core.solveQuery program query of
          Nothing -> annotate (maybe "" id (Core.coreSupports program query)) >> failure
          Just items -> do
            observe query items === observe query (Reference.solveQuery program query)
            observe query items === observe query (Machine.solveQuery program query)
            -- Collect at nearly every call: relocation must be invisible.
            case Core.solveQueryWith 1 program query of
              Nothing -> failure
              Just stressed -> observe query stressed === observe query items

-- | A construct outside the subset makes the facade fall back rather than
-- fail, and a runtime abandonment continues the same stream.
prop_fallback :: Property
prop_fallback = withTests 1 . property $ do
  let source = unlines ["<- notable.", "p : dynamic.", "q X <- X = 1."]
  program <- either (\e -> annotate e >> failure) pure (loadProgramText source)
  query <- either (\e -> annotate e >> failure) pure (parseQuery "q Y, Z in 1 .. 3, p X?")
  Core.coreSupports program query === Nothing
  observe query (Core.solveQueryOrFallback program query) === observe query (Reference.solveQuery program query)
  let constrained = unlines ["<- notable.", "r X Y <- X != Y, X = 1, Y = 2."]
  program' <- either (\e -> annotate e >> failure) pure (loadProgramText constrained)
  query' <- either (\e -> annotate e >> failure) pure (parseQuery "r A B?")
  Core.coreSupports program' query' === Nothing
  observe query' (Core.solveQueryOrFallback program' query') === observe query' (Reference.solveQuery program' query')
  outcome <- evalIO (Core.coreOutcome program' query')
  outcome === Right 1

-- Keep the large declared-tail regression without asking the legacy machine
-- to walk tens of thousands of success guards at every return. The expected
-- sum is independent of all three evaluators, and collection is exercised.
prop_large_declared_tail :: Property
prop_large_declared_tail = withTests 1 . property $ do
  loaded <- evalIO (loadFile "test/core/parity-contracts.infera")
  (program, _) <- either (\e -> annotate e >> failure) pure loaded
  query <- either (\e -> annotate e >> failure) pure (parseQuery "count 50000 0 R?")
  let expected = Observed ["R = 1250025000"] [] False
  case Core.solveQuery program query of
    Nothing -> failure
    Just items -> observe query items === expected
  case Core.solveQueryWith 256 program query of
    Nothing -> failure
    Just items -> observe query items === expected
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
    forM_ [Core.solveQuery program query, Core.solveQueryWith 1 program query] $ \run -> case run of
      Nothing -> failure
      Just items -> observe query items === expected

-- A wide structure grows the unboxed mark stack beyond its initial size.
-- Repeated temporary structures then grow and reuse the collection scratch
-- arrays; stale forwarding entries must not resurrect an earlier graph.
prop_collection_workspace :: Property
prop_collection_workspace = withTests 1 . property $ do
  program <- either (\e -> annotate e >> failure) pure (loadProgramText "<- notable. touch X.")
  let wide n = Compound "wide" (replicate n (IntLit 7))
      query = Query [Compound "touch" [wide n] | n <- 6000 : replicate 16 25000] [] 0
      expected = observe query (Reference.solveQuery program query)
  case Core.solveQueryWith 1 program query of
    Nothing -> failure
    Just items -> observe query items === expected
  outcome <- evalIO (Core.coreOutcome program query)
  outcome === Right 1

coreGroup :: Group
coreGroup = Group "core engine"
  ([(fromString ("parity_" ++ file), prop_parity file) | file <- parityFiles]
    ++ [("fallback", prop_fallback), ("large_declared_tail", prop_large_declared_tail),
        ("trail_fills_under_kernels", prop_trail_fills_under_kernels),
        ("collection_workspace", prop_collection_workspace)])
