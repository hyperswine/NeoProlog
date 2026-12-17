-- | The core resolution engine behind the public lazy 'Search' boundary.
--
-- 'solveQuery' returns the same immutable item stream as the reference
-- engine. Internally one mutable machine runs in 'IO' and the
-- list is produced by interleaved resumption: each element forces the
-- previous one, so the sequence is a function of the program and query
-- alone, consuming a prefix is safe, and a retained 'Found' state stays
-- valid because it was exported when it was produced.
module Infera.Core
  ( solveQuery,
    solveQueryWith,
    coreSupports,
    coreOutcome,
  )
where

import Infera.Stratification (needsReference)
import qualified Infera.Engine.Reference as Reference
import Infera.Syntax (queryGoals)
import Infera.Core.Compile (CoreProgram (..), Unsupported (..), compileProgram, programScope)
import Infera.Core.Run (Step (..), runCore, runCoreWith)
import Infera.Engine.Reference (Search)
import Infera.Program (Program)
import Infera.Syntax (Query)
import System.IO.Unsafe (unsafeInterleaveIO, unsafePerformIO)

-- | Solve a query. Programs that need attributed variables or the
-- well-founded semantics run on the reference engine. A goal on attributes
-- that only a running program builds is found during the run: the rest of
-- the stream then comes from the reference engine, without the items already
-- produced. Solving is a function of program and query, so both agree on
-- that prefix.
solveQuery :: Program -> Query -> Search
solveQuery = solveWith runCore

-- | 'solveQuery' with an explicit initial collection threshold in cells.
solveQueryWith :: Int -> Program -> Query -> Search
solveQueryWith limit = solveWith (runCoreWith limit)

solveWith :: (Program -> Query -> IO (a, IO Step)) -> Program -> Query -> Search
solveWith _ program query | needsReference program (queryGoals query) = Reference.solveQuery program query
solveWith start program query = unsafePerformIO $ do
  (_, first) <- start program query
  stream (0 :: Int) first
  where
    stream produced next = unsafeInterleaveIO $ do
      step <- next
      case step of
        Stop -> pure []
        Yield item continue -> (item :) <$> stream (produced + 1) continue
        Abandon _ -> pure (drop produced (Reference.solveQuery program query))
{-# NOINLINE solveWith #-}

-- | Nothing when every construct of this program and query runs on the
-- core, otherwise the first one that would make a run fall back. The program
-- half comes from its loaded image, so this compiles only the query's goals
-- and starts no machine.
coreSupports :: Program -> Query -> Maybe String
coreSupports program query | needsReference program (queryGoals query) = Just "attributed variables use the interpreter"
coreSupports program query = unsafePerformIO $ do
  scope <- programScope program
  compiled <- compileProgram scope query
  pure $ case compiled of
    Left (Unsupported reason) -> Just reason
    Right core -> cpUnsupported core
{-# NOINLINE coreSupports #-}

-- | Run a query to completion on the core alone: the item count, or the
-- reason the run was abandoned.
coreOutcome :: Program -> Query -> IO (Either String Int)
coreOutcome program query | needsReference program (queryGoals query) = pure (Left "attributed variables use the interpreter")
coreOutcome program query = do
  (_, first) <- runCore program query
  let go count next = do
        step <- next
        case step of
          Stop -> pure (Right count)
          Yield _ continue -> go (count + 1 :: Int) continue
          Abandon reason -> pure (Left reason)
  go 0 first
