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
import MachineHeapTest (machineHeapGroup)
import MachineControlTest (machineControlGroup)
import MachineSubsearchTest (machineSubsearchGroup)
import MachineCLPTest (machineCLPGroup)
import MachineBreadboardTest (machineBreadboardGroup)
import MachineTailTest (machineTailGroup)
import MachineReclaimTest (machineReclaimGroup)
import PerformanceDiagnosticTest (performanceDiagnosticGroup)
import MachineStructuredTailTest (machineStructuredTailGroup)
import MachineBuiltinTest (machineBuiltinGroup)
import MachineTableTest (machineTableGroup)
import MachineSnapshotTest (machineSnapshotGroup)
import MachineGeneralTailTest (machineGeneralTailGroup)
import MachineTailProofTest (machineTailProofGroup)
import MachineTraceTest (machineTraceGroup)
import MachineGraphReuseTest (machineGraphReuseGroup)
import MachineEnvironmentTest (machineEnvironmentGroup)
import MachineGeneralReclaimTest (machineGeneralReclaimGroup)
import MachineInternalTailTest (machineInternalTailGroup)
import MachineNormalizeTest (machineNormalizeGroup)
import CompileTest (compileGroup)
import JitEncodingTest (jitEncodingGroup, jitNativeGroup)
import MachineBytecodeTest (machineBytecodeGroup)
import MachineBytecodeHeapTest (machineBytecodeHeapGroup)
import MachineHeadTest (machineHeadGroup)
import MachineLifetimeTest (machineLifetimeGroup)
import MachineCompiledControlTest (machineCompiledControlGroup)
import MachineCacheTest (machineCacheGroup)
import MachineOperandTest (machineOperandGroup)
import CoreTest (coreGroup)
import CoreConstraintTest (coreConstraintGroup)
import MutableCLPTest (mutableCLPGroup)
import CoreDecisionTest (coreDecisionGroup)
import CoreDeltaTest (coreDeltaGroup)
import CoreLivenessTest (coreLivenessGroup)
import CoreSlotsTest (coreSlotsGroup)
import MachineTypedBuiltinTest (machineTypedBuiltinGroup)
import MachineOpaqueScopeTest (machineOpaqueScopeGroup)
import System.Environment (getArgs)
import Data.List (isPrefixOf)
import System.Exit (exitFailure)

groups :: [(String, Group)]
groups =
  [ ("core", inferaGroup), ("models", correctnessGroup), ("mines", minesweeperGroup),
    ("inference", inferenceGroup), ("clp", clpPerformanceGroup), ("breadboard", breadboardGroup),
    ("tabling", tablingGroup), ("termination", terminationGroup), ("well-founded", wellFoundedGroup), ("machine-heap", machineHeapGroup),
    ("machine-control", machineControlGroup), ("machine-subsearch", machineSubsearchGroup),
    ("machine-clp", machineCLPGroup), ("machine-breadboard", machineBreadboardGroup),
    ("machine-tail", machineTailGroup), ("machine-reclaim", machineReclaimGroup),
    ("diagnostics", performanceDiagnosticGroup), ("machine-structured", machineStructuredTailGroup),
    ("machine-builtins", machineBuiltinGroup), ("machine-tables", machineTableGroup),
    ("machine-snapshots", machineSnapshotGroup), ("machine-general-tail", machineGeneralTailGroup),
    ("machine-tail-proof", machineTailProofGroup), ("machine-trace", machineTraceGroup),
    ("machine-graph-reuse", machineGraphReuseGroup), ("machine-environment", machineEnvironmentGroup),
    ("machine-general-reclaim", machineGeneralReclaimGroup),
    ("machine-internal-tail", machineInternalTailGroup),
    ("machine-normalize", machineNormalizeGroup),
    ("compile", compileGroup),
    ("jit-encoding", jitEncodingGroup),
    ("jit-native", jitNativeGroup),
    ("machine-bytecode", machineBytecodeGroup),
    ("machine-bytecode-heap", machineBytecodeHeapGroup),
    ("machine-head", machineHeadGroup),
    ("machine-lifetime", machineLifetimeGroup),
    ("machine-compiled-control", machineCompiledControlGroup),
    ("machine-cache", machineCacheGroup),
    ("machine-operands", machineOperandGroup),
    ("core-engine", coreGroup),
    ("core-native-clp", coreConstraintGroup),
    ("mutable-clp", mutableCLPGroup),
    ("core-decisions", coreDecisionGroup),
    ("core-delta", coreDeltaGroup),
    ("core-liveness", coreLivenessGroup),
    ("core-slots", coreSlotsGroup),
    ("machine-typed-builtin", machineTypedBuiltinGroup),
    ("machine-opaque-scope", machineOpaqueScopeGroup)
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
