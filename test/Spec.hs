module Main (main, replay) where

import Control.Monad (unless)
import System.Environment (lookupEnv, setEnv)
import Data.String (fromString)
import Hedgehog
import InferaTest (inferaGroup)
import CorrectnessTest (correctnessGroup)
import MinesweeperTest (minesweeperGroup)
import InferenceTest (inferenceGroup)
import CLPPerformanceTest (clpPerformanceGroup)
import BreadboardTest (breadboardGroup)
import TablingTest (tablingGroup)
import TerminationTest (terminationGroup)
import WellFoundedTest (wellFoundedGroup)
import PerformanceDiagnosticTest (performanceDiagnosticGroup)
import JitEncodingTest (jitEncodingGroup, jitNativeGroup)
import CoreTest (coreGroup)
import CoreConstraintTest (coreConstraintGroup)
import MutableCLPTest (mutableCLPGroup)
import CoreDecisionTest (coreDecisionGroup)
import CoreDeltaTest (coreDeltaGroup)
import CoreLivenessTest (coreLivenessGroup)
import CoreSlotsTest (coreSlotsGroup)
import System.Environment (getArgs)
import ParityBreadboardTest (parityBreadboardGroup)
import ParityBuiltinTest (parityBuiltinGroup)
import ParityAnswersTest (parityAnswersGroup)
import ParityCLPTest (parityCLPGroup)
import ParityControlTest (parityControlGroup)
import ParityGraphReuseTest (parityGraphReuseGroup)
import ParitySubsearchTest (paritySubsearchGroup)
import ParityTableTest (parityTableGroup)
import TraceTest (traceGroup)
import Data.List (isPrefixOf)
import System.Exit (exitFailure)

groups :: [(String, Group)]
groups =
  [ ("core", inferaGroup), ("models", correctnessGroup), ("mines", minesweeperGroup),
    ("inference", inferenceGroup), ("clp", clpPerformanceGroup), ("breadboard", breadboardGroup),
    ("tabling", tablingGroup), ("termination", terminationGroup), ("well-founded", wellFoundedGroup),
    ("diagnostics", performanceDiagnosticGroup),
    ("jit-encoding", jitEncodingGroup),
    ("jit-native", jitNativeGroup),
    ("core-engine", coreGroup),
    ("core-native-clp", coreConstraintGroup),
    ("mutable-clp", mutableCLPGroup),
    ("core-decisions", coreDecisionGroup),
    ("core-delta", coreDeltaGroup),
    ("core-liveness", coreLivenessGroup),
    ("core-slots", coreSlotsGroup),
    ("trace", traceGroup),
    ("parity-breadboard", parityBreadboardGroup),
    ("parity-builtin", parityBuiltinGroup),
    ("parity-answers", parityAnswersGroup),
    ("parity-clp", parityCLPGroup),
    ("parity-control", parityControlGroup),
    ("parity-graphreuse", parityGraphReuseGroup),
    ("parity-subsearch", paritySubsearchGroup),
    ("parity-table", parityTableGroup)
  ]

main :: IO ()
main = do
  -- The engine has no depth limit by default: an infinite tail loop runs
  -- forever in constant memory. Tests that drive the default entry point
  -- into such loops choose an explicit bound, as a user would.
  depth <- lookupEnv "INFERA_MAX_DEPTH"
  maybe (setEnv "INFERA_MAX_DEPTH" "100000") (const (pure ())) depth
  arguments <- getArgs
  selected <- case arguments of
    [] -> pure groups
    ["--group", prefix] | not (null prefix), let matches = filter (isPrefixOf prefix . fst) groups,
      not (null matches) -> pure matches
    _ -> fail "Usage: infera-test [--group NAME_PREFIX]"
  results <- mapM (checkSequential . snd) selected
  unless (and results) exitFailure

-- Paste the property name, seed and shrink path from a failure report into
-- GHCi to reproduce precisely the minimized counterexample.
replay :: String -> Seed -> String -> IO ()
replay name seed path =
  case lookup (fromString name) (concatMap (groupProperties . snd) groups) of
    Nothing -> fail ("Unknown property: " ++ name)
    Just prop -> recheckAt seed (fromString path) prop
