{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE FlexibleContexts #-}

-- | The core driver: an explicit continuation, a choice-point stack with
-- trail marks, inline control scopes and heap-native builtins.
--
-- The driver returns to its caller whenever an item must be delivered
-- ('Yield'); the caller resumes the same mutable machine by running the
-- supplied action. Nothing is copied to save or restore a branch: a choice
-- point records heap, trail and scope marks, and backtracking
-- unwinds to them.
module Infera.Core.Run
  ( Step (..),
    runCore,
    runCoreWith,
    runCoreWithStats,
    runCoreWithPropagationStats,
    runCoreWithSlotStats,
  )
where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.List (foldl', groupBy, sort, sortBy)
import Data.Ord (comparing)
import Data.Array ((!))
import qualified Data.Array.IArray as IA
import Data.Array.Base (getNumElements, numElements, unsafeAt, unsafeRead, unsafeWrite)
import Data.Bits ((.|.), (.&.), shiftR, xor, finiteBitSize)
import Data.Array.IO (IOArray, IOUArray, newArray, newArray_)
import Data.Array.Unboxed (UArray)
import Data.IORef
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import Data.Maybe (isJust, isNothing)
import Foreign.Ptr (Ptr)
import Infera.Arith (NumericValue (..), compareNumeric, numericDouble, numericTerm)
import qualified Infera.CLP as CLP
import qualified Infera.CLP.Mutable as Mutable
import qualified Infera.Core.Assoc as NativeAssoc
import qualified Infera.Core.Constraint as NativeConstraint
import Infera.Core.Compile
import Infera.TermToolkit (compareTerms)
import Infera.Core.Jit (JitKernel (..), invokeJitKernel, invokeJitKernelWith, invokeScanKernel, jitEnabled, jitRerunFree, resumeClauseUnit)
import Infera.Core.Jit.IR (jitBailout, jitFailure, jitSuccess)
import Infera.Core.Ops
import qualified Infera.Core.Liveness as Liveness
import qualified Infera.Core.Delta as Delta
import Infera.Core.Store
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Sequence as Seq
import Data.Foldable (toList)
import Infera.Engine.Reference (Env (..), SearchItem (..), SolverState (..), TableEntry (..), initialState, maxResolutionDepth, maxTableIterations, mkEnv)
import qualified Infera.Engine.Reference as Reference
import Infera.Error (PredKey, SolveError (..))
import qualified Infera.Program as P
import qualified Infera.Syntax as S
import Infera.Syntax (Term (..))
import Infera.Unify (canonicalize, emptySubst, instantiate, unifyPlain)
import System.IO (hPutStrLn, stderr)
import System.IO.Unsafe (unsafePerformIO)
import System.Environment (lookupEnv)

import Infera.Error (showPredKey)

traceOn :: Bool
traceOn = unsafePerformIO (maybe False (const True) <$> lookupEnv "INFERA_CORE_TRACE")
{-# NOINLINE traceOn #-}

traceMsg :: String -> IO ()
traceMsg msg = when traceOn (hPutStrLn stderr msg)


-- | Dynamic facts per predicate, oldest first. Immediate 1- and 2-argument
-- ground facts are stored as unboxed words to avoid heap export/import.
data DynFact
  = DFImm1 !Word'
  | DFImm2 !Word' !Word'
  | DFTerm !Term !Int

type DynamicDb = Map.Map PredKey (Seq.Seq DynFact)

data Step
  = Stop
  | Yield SearchItem (IO Step)
  | -- | a construct outside the supported subset was reached at runtime
    Abandon String

-- Continuations. 'CGoals' carries the activation base, the cut barrier
-- (choice height at clause entry) and the activation depth.
data Cont
  = CDone
  | CGoals [Goal] !Int !Int !Int Cont
  | -- | after a contract-bearing call: commit height (-1 none), guard base
    -- (-1 none: guards at or above it are marked, and removed on commit),
    -- output check
    CReturn !Int !Int !(Maybe (PredKey, P.Signature, [Word'])) !Int Cont
  | -- | condition succeeded: cut to the sentinel, run the then-goals
    CExitIf !Int [Goal] !Int !Int !Int Cont
  | -- | negated goal succeeded (sentinel, flag, depth)
    CExitNot !Int !(IORef Bool) !Int
  | -- | a findall solution: copy the template and look for more
    -- (sentinel, results, template, base, entry heap, depth)
    CExitFindAll !Int !(IORef [Copy]) Pattern !Int !Int !Int
  | -- | streaming count and depth; no copied template roots
    CExitCount !(IORef Integer) !Int
  | -- | a solution of a tabled fixpoint iteration
    CExitTable !(IORef Fix)
  | -- | a candidate of a minimize scope: cost pattern, base, state ref
    CExitMinimize Pattern !Int !(IORef Minimum)
  | -- | a suspended clause instruction stream: code, pc, activation base,
    -- cut barrier, depth, fused commit height (-1 none), fused guard base (-1 none)
    CStream !ClauseStream !Int !Int !Int !Int !Int !Int Cont
  | -- | resume labeling these variables once the attribute hooks of the
    -- last labeled value have run
    CLabel [S.VarId] Cont
  | -- | resume a minimize node once attribute hooks have run: True picks the
    -- next variable, False first bounds the cost again (cost, variables,
    -- incumbent)
    CMinNode !Bool Term [S.VarId] !(IORef Minimum) Cont

-- | One choice point, as a value. The stack itself is stored in 'Choices';
-- this record is built only on cold paths (collection, invariant checks).
data Choice = Choice
  { chH :: !Int,
    chTR :: !Int,
    chScopes :: !Int,
    -- | branch-local tables
    chTables :: Map.Map Term TableEntry,
    -- | branch-local dynamic facts
    chDynamic :: DynamicDb,
    -- | branch-local constraint store and watched cells
    chStore :: Maybe Mutable.Mark,
    chWatched :: IS.IntSet,
    -- | branch-local attributed variables (cell addr -> module -> value word)
    chAttrs :: IM.IntMap (Map.Map String Word'),
    chAlt :: !Alt
  }

data Alt
  = -- | the call's candidates, saved argument address, depth, continuation;
    -- the next candidate's position is the choice's 'markNext'
    AltClauses !Pred !(UArray Int Int) !Int !Int Cont
  | AltGoals [Goal] !Int !Int !Int Cont
  | AltNot !(IORef Bool) !(IORef [SearchItem]) Cont
  | AltIf !(IORef Int) (Maybe ([Goal], Int, Int, Int)) Cont
  | AltFindAll !(IORef [Copy]) !(IORef [SearchItem]) Pattern !Int !Int Cont
  | AltCount !(IORef Integer) !(IORef [SearchItem]) Pattern !Int !Int Cont
  | -- | remaining reference items of a delegated goal and the substitution
    -- the goal started from
    AltLeaf [SearchItem] !(IM.IntMap Term) Cont
  | -- | native labeling retries own heap/trail and CLP rollback together
    AltLabel [S.VarId] !S.VarId [Integer] Cont
  | -- | retry recomputes the domain under the current incumbent
    AltOptimize [S.VarId] !S.VarId !Integer !Term !(IORef Minimum) Cont
  | -- | sentinel of a tabled fixpoint iteration
    AltTable !(IORef Fix)
  | -- | remaining table answers to consume: answers, saved call address,
    -- arity, continuation
    AltAnswers [(Term, Int)] !Int !Int Cont
  | -- | remaining facts a retract may remove: (index, fact, size), key,
    -- saved term cell, continuation
    AltRetract [(Int, Term, Int)] !PredKey !Int Cont
  | -- | sentinel of a minimize scope
    AltMinimize !(IORef Minimum) !(IORef [SearchItem]) Cont
  | -- | remaining native choice frames on a clause unit's stack
    AltNative !Pred !JitKernel !Int !Int !Int !Int Cont
  | -- | remaining dynamic facts to consume
    AltDynFacts !PredKey !(Seq.Seq DynFact) !Int !Int Cont
  | -- | the next integer of a native between, its upper bound, the saved
    -- cell holding the target, continuation
    AltBetween !Integer !Integer !Int Cont

-- | The state of a minimize scope: entry marks and the best candidate so
-- far as the bindings it made to older cells, its tables and facts.
data Minimum = Minimum
  { mnEntryHeap :: !Int,
    mnEntryTrail :: !Int,
    mnBest :: Maybe (Integer, [(Int, Copy)], Map.Map Term TableEntry, DynamicDb, CLP.Store, IS.IntSet, [(Copy, Map.Map String Copy)])
  }

-- | The state of one tabled call's fixpoint, as in the reference engine.
data Fix = Fix
  { fxKey :: Term,
    fxPred :: !Pred,
    -- | saved call arguments (arity cells)
    fxArgs :: !Int,
    fxDepth :: !Int,
    -- | the running table map of the fixpoint (the reference's @tables'@)
    fxTables :: Map.Map Term TableEntry,
    -- | Entry tables are restored if a speculative delta round observes an
    -- issue; the ordinary evaluator then replays the complete fixpoint.
    fxInitialTables :: Map.Map Term TableEntry,
    -- | Proven recursive clause ordinals; Nothing uses full iteration.
    fxDeltaClauses :: Maybe [Int],
    fxDelta :: [(Term, Int)],
    fxAnswers :: [(Term, Int)],
    fxSet :: Set.Set Term,
    fxIteration :: !Int,
    -- | this iteration's extracted answers, newest first
    fxFound :: [(Term, Int)],
    -- | completed entries seen in this iteration's solutions
    fxCompleted :: Map.Map Term TableEntry,
    fxIssues :: !(IORef [SearchItem]),
    fxCont :: Cont,
    -- | a solution bound a constrained variable: evaluate plainly instead
    fxUnsafe :: !Bool,
    -- | length of 'mCompletedLog' when this iteration began
    fxCompletedMark :: !Int
  }

-- | The choice stack. The marks (heap, trail and scope depth) are unboxed; the alternative and the branch-local state are
-- pointers stored in boxed arrays. Pushing a choice allocates only its
-- alternative.
data Choices = Choices
  { csMarks :: !(IOUArray Int Int),
    csAlts :: !(IOArray Int Alt),
    csTables :: !(IOArray Int (Map.Map Term TableEntry)),
    csDynamic :: !(IOArray Int (DynamicDb)),
    csStore :: !(IOArray Int (Maybe Mutable.Mark)),
    csWatched :: !(IOArray Int IS.IntSet),
    csAttrs :: !(IOArray Int (IM.IntMap (Map.Map String Word')))
  }

markStride, markH, markTR, markScopes, markNext :: Int
markStride = 4
markH = 0
markTR = 1
markScopes = 2
-- | the position of the next candidate of an 'AltClauses'; others ignore it
markNext = 3

-- Machine counters, unboxed: the choice height, the guard height and the
-- number of open issue scopes.
counterChoices, counterGuards, counterScopes :: Int
counterChoices = 0
counterGuards = 1
counterScopes = 2

-- Issue scopes: a negation or findall buffers issues until its outcome is
-- known; a condition only counts them.
data Scope = SBuffer !(IORef [SearchItem]) | SCount !(IORef Int)

-- A copied answer. Cells older than the boundary are kept by reference;
-- younger free variables become fresh. A findall copies with boundary 0, so
-- every free variable is fresh (3.0); a minimum winner keeps older cells.
data Copy = CpRef !Int | CpFresh !Int !(Maybe Int) | CpWord !Word' | CpStruct !Word' [Copy]

-- Scratch storage belongs to one query, and contains no logical roots.
-- Reuse it across collections; every active entry is rewritten before read.
data GCWorkspace = GCWorkspace
  { gcForward :: !(IOUArray Int Int),
    gcTrailForward :: !(IOUArray Int Int)
  }

data Machine = Machine
  { mStore :: !Store,
    mProgram :: !P.Program,
    mEnv :: !Env,
    mCore :: !CoreProgram,
    mChoices :: !(IORef Choices),
    mCounters :: !(IOUArray Int Int),
    mScopes :: !(IORef [Scope]),
    -- | determinism guards: per entry the choice height at its push, its
    -- success flag and its interned key with the required determinism
    mGuards :: !(IORef (IOUArray Int Int)),
    mGuardKeys :: !(IORef (Map.Map PredKey Int, IM.IntMap PredKey)),
    mTables :: !(IORef (Map.Map Term TableEntry)),
    mDynamic :: !(IORef (DynamicDb)),
    -- | Lazily initialized mutable propagation state and its empty mark.
    -- Choices contain trail marks; immutable stores exist only at exports.
    mCLP :: !(IORef (Maybe (Mutable.MutableStore, Mutable.Mark))),
    mPropagationStats :: !Bool,
    -- | cells of variables the store may mention, by logical id
    mVarCells :: !(IORef (IM.IntMap Int)),
    -- | addresses of watched variables (branch-local)
    mWatched :: !(IORef IS.IntSet),
    -- | attributed variables (cell addr -> module -> value word, branch-local)
    mAttrs :: !(IORef (IM.IntMap (Map.Map String Word'))),
    mGCWorkspace :: !(IORef (Maybe GCWorkspace)),
    mSlotStats :: !(Maybe (IORef (Int, Int, Int))),
    -- | Every table completed so far, newest first, with its length. Append
    -- only and never restored on backtracking: a completed table of a pure
    -- call is valid in every branch. A fixpoint reads only the entries
    -- completed since its iteration began (see 'fxCompletedMark'), instead
    -- of filtering the whole table map on every answer.
    mCompletedLog :: !(IORef (Int, [(Term, TableEntry)])),
    -- | 'directTarget' decisions by closure functor (an atom as its negated
    -- id less one) and number of extra arguments: the predicate a dynamic
    -- call may enter directly, or Nothing for the general path.
    mDirectCalls :: !(IORef (Map.Map (Int, Int) (Maybe PredRef)))
  }

-- | Compile and start a query. Left names the construct that puts the
-- program outside the supported subset; Right produces the first step.
runCore :: P.Program -> S.Query -> IO (Maybe String, IO Step)
runCore = runCoreWith initialCollectLimit

-- | Start with an explicit initial collection threshold (cells); tests use
-- a tiny one to collect at nearly every call. The first component names
-- the first construct that would abandon the run, if any.
runCoreWith :: Int -> P.Program -> S.Query -> IO (Maybe String, IO Step)
runCoreWith limit program query = do
  (reason, first, _) <- runCoreWithStats limit program query
  pure (reason, first)

-- | Collection evidence for acceptance tests. Normal solving does not poll
-- this action; counters change only when collection actually runs.
runCoreWithStats :: Int -> P.Program -> S.Query -> IO (Maybe String, IO Step, IO (Int, Int, Int))
runCoreWithStats limit program query = do
  (reason, first, collections, _, _) <- startCore False False limit program query
  pure (reason, first, collections)

-- | Optional counters prove that acceptance examples use mutable propagation.
-- Normal execution leaves per-reduction counters disabled.
runCoreWithPropagationStats :: Int -> P.Program -> S.Query -> IO (Maybe String, IO Step, IO (Int, Int, Int))
runCoreWithPropagationStats limit program query = do
  (reason, first, _, propagation, _) <- startCore True False limit program query
  pure (reason, first, propagation)

-- | Allocated activation frames, reused tail frames and reused slot cells.
-- Normal solving leaves these per-clause counters disabled.
runCoreWithSlotStats :: Int -> P.Program -> S.Query -> IO (Maybe String, IO Step, IO (Int, Int, Int))
runCoreWithSlotStats limit program query = do
  (reason, first, _, _, slots) <- startCore False True limit program query
  pure (reason, first, slots)

startCore :: Bool -> Bool -> Int -> P.Program -> S.Query -> IO (Maybe String, IO Step, IO (Int, Int, Int), IO (Int, Int, Int), IO (Int, Int, Int))
startCore measured measureSlots limit program query = do
  scope <- programScope program
  store <- newStore (scopeSymbols scope)
  writeReg store rGCLIM limit
  compiled <- compileProgram scope query
  case compiled of
    Left (Unsupported reason) -> pure (Just reason, pure (Abandon reason), collectionStats store, pure (0, 0, 0), pure (0, 0, 0))
    Right core -> do
      choices <- newChoices 1024
      counters <- newArray (0, 3) 0
      guards <- newArray (0, 3 * 1024 - 1) 0
      slots <- if measureSlots then Just <$> newIORef (0, 0, 0) else pure Nothing
      m <- Machine store program (mkEnv program) core <$> newIORef choices <*> pure counters <*> newIORef []
        <*> newIORef guards <*> newIORef (Map.empty, IM.empty)
        <*> newIORef Map.empty <*> newIORef Map.empty
        <*> newIORef Nothing <*> pure measured <*> newIORef IM.empty <*> newIORef IS.empty <*> newIORef IM.empty <*> newIORef Nothing <*> pure slots
        <*> newIORef (0, []) <*> newIORef Map.empty
      _ <- allocCells store (max 1 (cpQueryVars core))
      setFreshId store (cpQueryVars core)
      writeIORef (mVarCells m) (IM.fromList [(i, i) | i <- [0 .. cpQueryVars core - 1]])
      let propagation = readIORef (mCLP m) >>= maybe (pure (0, 0, 0)) (Mutable.statistics . fst)
      pure (cpUnsupported core, run m (CGoals (cpQuery core) 0 0 0 CDone), collectionStats store, propagation, maybe (pure (0, 0, 0)) readIORef slots)

constraintKernel :: Machine -> IO Mutable.MutableStore
constraintKernel m = do
  current <- readIORef (mCLP m)
  case current of
    Just (kernel, _) -> pure kernel
    Nothing -> do
      kernel <- Mutable.newWithStats (mPropagationStats m) CLP.emptyStore
      root <- Mutable.mark kernel
      writeIORef (mCLP m) (Just (kernel, root))
      pure kernel

-- | No variable has a domain or a constraint.
noConstraints :: Machine -> IO Bool
noConstraints m = readIORef (mCLP m) >>= maybe (pure True) (fmap IS.null . Mutable.watched . fst)

constraintSnapshot :: Machine -> IO CLP.Store
constraintSnapshot m = readIORef (mCLP m) >>= maybe (pure CLP.emptyStore) (Mutable.freeze . fst)

constraintMark :: Machine -> IO (Maybe Mutable.Mark)
constraintMark m = readIORef (mCLP m) >>= traverse (Mutable.mark . fst)

refreshCLPFlag :: Machine -> IO ()
refreshCLPFlag m = do
  clpEmpty <- noConstraints m
  attrs <- readIORef (mAttrs m)
  writeReg (mStore m) rCLP (if clpEmpty && IM.null attrs then 0 else 1)
{-# INLINE refreshCLPFlag #-}

restoreConstraints :: Machine -> Maybe Mutable.Mark -> IO ()
restoreConstraints m saved = do
  current <- readIORef (mCLP m)
  case current of
    Nothing -> pure ()
    Just (kernel, root) -> Mutable.rollback kernel (maybe root id saved)
  refreshCLPFlag m

importConstraints :: Machine -> CLP.Store -> IO ()
importConstraints m snapshot = constraintKernel m >>= (`Mutable.replaceStore` snapshot)

-- No surviving choice can refer to these marks. Reclaim deterministic
-- propagation history at goal/answer boundaries without copying the store.
compactConstraints :: Machine -> IO ()
compactConstraints m = do
  current <- readIORef (mCLP m)
  case current of
    Nothing -> pure ()
    Just (kernel, _) -> do
      top <- choiceTop m
      when (top == 0) $ do
        root <- Mutable.commit kernel
        writeIORef (mCLP m) (Just (kernel, root))

-- ─── choice stack ────────────────────────────────────────────────────────────

pushChoice :: Machine -> Alt -> IO Int
pushChoice m alt = do
  saved <- constraintMark m
  pushChoiceWithStore m saved alt

pushChoiceWithStore :: Machine -> Maybe Mutable.Mark -> Alt -> IO Int
pushChoiceWithStore m store alt = do
  let s = mStore m
  h <- heapTop s
  tr <- trailTop s
  scopes <- unsafeRead (mCounters m) counterScopes
  top <- choiceTop m
  cs <- choicesFor m top
  let marks = csMarks cs
      at = top * markStride
  unsafeWrite marks (at + markH) h
  unsafeWrite marks (at + markTR) tr
  unsafeWrite marks (at + markScopes) scopes
  unsafeWrite marks (at + markNext) 1
  unsafeWrite (csAlts cs) top alt
  readIORef (mTables m) >>= unsafeWrite (csTables cs) top
  readIORef (mDynamic m) >>= unsafeWrite (csDynamic cs) top
  unsafeWrite (csStore cs) top store
  readIORef (mWatched m) >>= unsafeWrite (csWatched cs) top
  readIORef (mAttrs m) >>= unsafeWrite (csAttrs cs) top
  setChoiceTop m (top + 1)
  setHb s h
  pure top

-- | Push a choice point whose heap and trail marks are given rather than
-- read: the state before a shallow head match. The next candidate's position
-- is @next@.
pushChoiceMarked :: Machine -> Int -> Int -> Int -> Alt -> IO Int
pushChoiceMarked m h tr next alt = do
  store <- constraintMark m
  let s = mStore m
  scopes <- unsafeRead (mCounters m) counterScopes
  top <- choiceTop m
  cs <- choicesFor m top
  let marks = csMarks cs
      at = top * markStride
  unsafeWrite marks (at + markH) h
  unsafeWrite marks (at + markTR) tr
  unsafeWrite marks (at + markScopes) scopes
  unsafeWrite marks (at + markNext) next
  unsafeWrite (csAlts cs) top alt
  readIORef (mTables m) >>= unsafeWrite (csTables cs) top
  readIORef (mDynamic m) >>= unsafeWrite (csDynamic cs) top
  unsafeWrite (csStore cs) top store
  readIORef (mWatched m) >>= unsafeWrite (csWatched cs) top
  readIORef (mAttrs m) >>= unsafeWrite (csAttrs cs) top
  setChoiceTop m (top + 1)
  setHb s h
  pure top
-- Inlined into 'shallowCandidates', its hot caller (a second caller made
-- GHC call it out of line, about 1% on deriv).
{-# INLINE pushChoiceMarked #-}

newChoices :: Int -> IO Choices
newChoices n =
  Choices <$> newArray (0, n * markStride - 1) 0 <*> newArray_ (0, n - 1) <*> newArray_ (0, n - 1)
    <*> newArray_ (0, n - 1) <*> newArray_ (0, n - 1) <*> newArray_ (0, n - 1) <*> newArray_ (0, n - 1)

-- | The stack with room for an entry at @top@, grown by doubling.
choicesFor :: Machine -> Int -> IO Choices
choicesFor m top = do
  cs <- readIORef (mChoices m)
  size <- getNumElements (csAlts cs)
  if top < size
    then pure cs
    else do
      grown <- newChoices (size * 2)
      let copy :: IOArray Int a -> IOArray Int a -> IO ()
          copy from to = forM_ [0 .. top - 1] $ \i -> unsafeRead from i >>= unsafeWrite to i
      forM_ [0 .. top * markStride - 1] $ \i -> unsafeRead (csMarks cs) i >>= unsafeWrite (csMarks grown) i
      copy (csAlts cs) (csAlts grown)
      copy (csTables cs) (csTables grown)
      copy (csDynamic cs) (csDynamic grown)
      copy (csStore cs) (csStore grown)
      copy (csWatched cs) (csWatched grown)
      copy (csAttrs cs) (csAttrs grown)
      writeIORef (mChoices m) grown
      pure grown

choiceTop, guardTop :: Machine -> IO Int
choiceTop m = unsafeRead (mCounters m) counterChoices
guardTop m = unsafeRead (mCounters m) counterGuards
{-# INLINE choiceTop #-}
{-# INLINE guardTop #-}

setChoiceTop, setGuardTop :: Machine -> Int -> IO ()
setChoiceTop m = unsafeWrite (mCounters m) counterChoices
setGuardTop m = unsafeWrite (mCounters m) counterGuards
{-# INLINE setChoiceTop #-}
{-# INLINE setGuardTop #-}

-- | One unboxed mark of choice @i@.
choiceMark :: Machine -> Int -> Int -> IO Int
choiceMark m i field = do
  cs <- readIORef (mChoices m)
  unsafeRead (csMarks cs) (i * markStride + field)
{-# INLINE choiceMark #-}

readChoice :: Machine -> Int -> IO Choice
readChoice m i = do
  cs <- readIORef (mChoices m)
  let at = i * markStride
  Choice
    <$> unsafeRead (csMarks cs) (at + markH)
    <*> unsafeRead (csMarks cs) (at + markTR)
    <*> unsafeRead (csMarks cs) (at + markScopes)
    <*> unsafeRead (csTables cs) i
    <*> unsafeRead (csDynamic cs) i
    <*> unsafeRead (csStore cs) i
    <*> unsafeRead (csWatched cs) i
    <*> unsafeRead (csAttrs cs) i
    <*> unsafeRead (csAlts cs) i

writeChoice :: Machine -> Int -> Choice -> IO ()
writeChoice m i ch = do
  cs <- readIORef (mChoices m)
  let at = i * markStride
  unsafeWrite (csMarks cs) (at + markH) (chH ch)
  unsafeWrite (csMarks cs) (at + markTR) (chTR ch)
  unsafeWrite (csMarks cs) (at + markScopes) (chScopes ch)
  unsafeWrite (csTables cs) i (chTables ch)
  unsafeWrite (csDynamic cs) i (chDynamic ch)
  unsafeWrite (csStore cs) i (chStore ch)
  unsafeWrite (csWatched cs) i (chWatched ch)
  unsafeWrite (csAttrs cs) i (chAttrs ch)
  unsafeWrite (csAlts cs) i (chAlt ch)

-- | Remove every choice at or above @h@ and its scopes.
cutTo :: Machine -> Int -> IO ()
cutTo m h = do
  top <- choiceTop m
  when (h < top) $ do
    choiceMark m h markScopes >>= truncateScopes m
    setChoiceTop m h
    refreshHb m
    trimGuardsAbove m h
    compactConstraints m

-- ─── determinism guards ──────────────────────────────────────────────────────

guardStride :: Int
guardStride = 3

-- | Push a guard for a call entered at the current choice height.
pushGuard :: Machine -> PredKey -> S.Det -> IO ()
pushGuard m key det = do
  (ids, names) <- readIORef (mGuardKeys m)
  keyId <- case Map.lookup key ids of
    Just i -> pure i
    Nothing -> do
      let i = Map.size ids
      writeIORef (mGuardKeys m) (Map.insert key i ids, IM.insert i key names)
      pure i
  height <- choiceTop m
  top <- guardTop m
  arr <- readIORef (mGuards m)
  size <- getNumElements arr
  arr' <-
    if (top + 1) * guardStride <= size
      then pure arr
      else do
        grown <- newArray (0, size * 2 - 1) 0
        forM_ [0 .. top * guardStride - 1] $ \i -> unsafeRead arr i >>= unsafeWrite grown i
        writeIORef (mGuards m) grown
        pure grown
  unsafeWrite arr' (top * guardStride) height
  unsafeWrite arr' (top * guardStride + 1) 0
  unsafeWrite arr' (top * guardStride + 2) (keyId * 2 + (if det == S.Multi then 1 else 0))
  setGuardTop m (top + 1)

-- | Record success for every guard at or above a base index.
markGuardsFrom :: Machine -> Int -> IO ()
markGuardsFrom m base = do
  top <- guardTop m
  arr <- readIORef (mGuards m)
  forM_ [base .. top - 1] $ \i -> unsafeWrite arr (i * guardStride + 1) 1

removeGuardsFrom :: Machine -> Int -> IO ()
removeGuardsFrom m base = guardTop m >>= setGuardTop m . min base

-- | Guards pushed above a choice height belong to calls a cut abandons.
trimGuardsAbove :: Machine -> Int -> IO ()
trimGuardsAbove m h = do
  arr <- readIORef (mGuards m)
  let go top
        | top == 0 = pure 0
        | otherwise = do
            height <- unsafeRead arr ((top - 1) * guardStride)
            if height > h then go (top - 1) else pure top
  guardTop m >>= go >>= setGuardTop m

-- | The topmost guard that backtracking into the current choice height
-- passes, removed: its key, required determinism and success flag.
popGuardAbove :: Machine -> Int -> IO (Maybe (PredKey, S.Det, Bool))
popGuardAbove m height = do
  top <- guardTop m
  if top == 0
    then pure Nothing
    else do
      arr <- readIORef (mGuards m)
      h <- unsafeRead arr ((top - 1) * guardStride)
      if h < height
        then pure Nothing
        else do
          flag <- unsafeRead arr ((top - 1) * guardStride + 1)
          code <- unsafeRead arr ((top - 1) * guardStride + 2)
          (_, names) <- readIORef (mGuardKeys m)
          setGuardTop m (top - 1)
          pure (Just (names IM.! (code `div` 2), if odd code then S.Multi else S.Det, flag /= 0))

refreshHb :: Machine -> IO ()
refreshHb m = do
  top <- choiceTop m
  if top == 0
    then setHb (mStore m) 0
    else do
      choiceMark m (top - 1) markH >>= setHb (mStore m)

truncateScopes :: Machine -> Int -> IO ()
truncateScopes m depth = do
  current <- unsafeRead (mCounters m) counterScopes
  let extra = current - depth
  when (extra > 0) $ do
    modifyIORef' (mScopes m) (drop extra)
    unsafeWrite (mCounters m) counterScopes depth

pushScope :: Machine -> Scope -> IO ()
pushScope m scope = do
  modifyIORef' (mScopes m) (scope :)
  unsafeRead (mCounters m) counterScopes >>= unsafeWrite (mCounters m) counterScopes . (+ 1)

-- ─── issues ──────────────────────────────────────────────────────────────────

-- | Deliver items in order through the enclosing scopes: a buffering scope
-- absorbs an item, a counting scope records it and lets it pass, and with
-- no scope the item reaches the consumer. Then continue with @k@.
raiseItems :: Machine -> [SearchItem] -> IO Step -> IO Step
raiseItems _ [] k = k
raiseItems m (item : rest) k = do
  scopes <- readIORef (mScopes m)
  absorbed <- deliver scopes
  if absorbed then raiseItems m rest k else pure (Yield item (raiseItems m rest k))
  where
    deliver [] = pure False
    deliver (SCount counter : outer) = do
      when (isError item || isExhausted item) (modifyIORef' counter (+ 1))
      deliver outer
    deliver (SBuffer buffer : _) = modifyIORef' buffer (item :) >> pure True

isError :: SearchItem -> Bool
isError (BranchError _) = True
isError _ = False

isExhausted :: SearchItem -> Bool
isExhausted BranchExhausted = True
isExhausted _ = False

isDependency :: SearchItem -> Bool
isDependency (ConsumedIncomplete _) = True
isDependency _ = False

raiseError :: Machine -> SolveError -> IO Step
raiseError m err = raiseItems m [BranchError err] (backtrack m)

-- ─── the driver ──────────────────────────────────────────────────────────────

run :: Machine -> Cont -> IO Step
run m cont = case cont of
  CGoals goals base barrier depth next -> runGoals m goals base barrier depth next
  _ -> do
    pending <- readReg (mStore m) rBOUND
    if pending > 0 then reconciled m cont else run' m cont

run' :: Machine -> Cont -> IO Step
run' m cont = case cont of
  CDone -> do
    compactConstraints m
    state <- exportState m
    pure (Yield (Found state) (backtrack m))
  CGoals goals base barrier depth next -> runGoals m goals base barrier depth next
  CStream stream pc base barrier depth commitHeight guardBase next -> do
    when (guardBase >= 0) (markGuardsFrom m guardBase)
    when (commitHeight >= 0) $ do
      cutTo m commitHeight
      when (guardBase >= 0) (removeGuardsFrom m guardBase)
    runStream m stream pc base barrier depth next
  CReturn commitHeight guardBase check _ next -> do
    problem <- case check of
      Nothing -> pure Nothing
      Just (key, signature, args) -> checkOutputs m key signature args
    case problem of
      Just err -> raiseError m err
      Nothing -> do
        -- The call that owns this frame and every call that merged into it
        -- succeeded: their guards are marked, and gone once committed.
        when (guardBase >= 0) (markGuardsFrom m guardBase)
        when (commitHeight >= 0) $ do
          cutTo m commitHeight
          when (guardBase >= 0) (removeGuardsFrom m guardBase)
        run m next
  CExitIf sentinel thenGoals base barrier depth next -> do
    cutTo m sentinel
    run m (CGoals thenGoals base barrier depth next)
  CExitNot sentinel flag _ -> do
    writeIORef flag True
    cutTo m (sentinel + 1)
    backtrack m
  CLabel variables next -> nativeLabel m variables next
  CMinNode True cost variables ref next -> nativeMinimumSelect m cost variables ref next
  CMinNode False cost variables ref next -> nativeMinimumNode m cost variables ref next
  CExitMinimize cost base ref -> do
    let s = mStore m
    mn <- readIORef ref
    costWord <- buildArg m base False cost
    value <- evalWord m costWord
    outcome <- case value of
      Left err -> pure (Left err)
      Right Nothing -> Left . InstantiationError <$> exportFor m costWord
      Right (Just (NVInt n)) -> pure (Right n)
      Right (Just bad) -> pure (Left (ExpectedInteger (numericTerm bad)))
    case outcome of
      Left err -> raiseItems m [BranchError err] (backtrack m)
      Right n -> do
        let better = case mnBest mn of
              Nothing -> True
              Just (current, _, _, _, _, _, _) -> n < current
        when better $ do
          trailArr <- trailPtr s
          top <- trailTop s
          -- All older cells are restored together. Number their copied
          -- fresh variables in one namespace, preserving both aliases and
          -- distinct variables across separate bound roots.
          copiedNames <- newIORef IM.empty
          -- Walk the trail downward: an odd entry restores the word below it.
          let scan !i acc
                | i < mnEntryTrail mn = pure acc
                | otherwise = do
                    entry <- peekAt trailArr i
                    if odd entry
                      then scan (i - 2) acc
                      else do
                        -- Only cells older than the scope survive it.
                        let addr = entry `div` 2
                        w <- readCell s addr
                        if addr >= mnEntryHeap mn || (tagOf w == tagRef && valOf w == addr)
                          then scan (i - 1) acc
                          else do
                            copy <- copyOutWith m copiedNames (mnEntryHeap mn) w
                            scan (i - 1) ((addr, copy) : acc)
          bound <- scan (top - 1) []
          attrs <- readIORef (mAttrs m)
          savedAttrs <-
            if IM.null attrs
              then pure []
              else forM (IM.toList attrs) $ \(addr, mods) -> do
                keyCopy <- copyOutWith m copiedNames (mnEntryHeap mn) (refWord addr)
                modsCopy <- Map.traverseWithKey (\_ w -> copyOutWith m copiedNames (mnEntryHeap mn) w) mods
                pure (keyCopy, modsCopy)
          tables <- readIORef (mTables m)
          dynamic <- readIORef (mDynamic m)
          store <- constraintSnapshot m
          watched <- readIORef (mWatched m)
          writeIORef ref mn {mnBest = Just (n, bound, tables, dynamic, store, watched, savedAttrs)}
        backtrack m
  CExitTable fixRef -> do
    fx <- readIORef fixRef
    (answer, count) <- canonicalCall m (fst (pKey (fxPred fx))) (fxArgs fx) (pArity (fxPred fx))
    (logLen, logged) <- readIORef (mCompletedLog m)
    bad <- callConstrained m (fxArgs fx) (pArity (fxPred fx))
    -- Tables completed since this iteration began; older completed entries
    -- are already in 'fxTables'. Newest first, so the left-biased union
    -- keeps the latest entry for a key, as the full map did.
    let fresh = Map.fromList (reverse (take (logLen - fxCompletedMark fx) logged))
    writeIORef fixRef fx
      { fxFound = (answer, count) : fxFound fx,
        fxCompleted = Map.union fresh (fxCompleted fx),
        fxUnsafe = fxUnsafe fx || bad
      }
    backtrack m
  CExitCount results _ -> do
    modifyIORef' results (+ 1)
    backtrack m
  CExitFindAll _ results template base entryHeap _ -> do
    word <- buildArg m base False template
    copy <- copyOut m 0 word
    modifyIORef' results (copy :)
    backtrack m

contDepth :: Cont -> Int
contDepth cont = case cont of
  CDone -> 0
  CGoals _ _ _ depth _ -> depth
  CReturn _ _ _ d _ -> d
  CExitIf _ _ _ _ depth _ -> depth
  CExitNot _ _ depth -> depth
  CExitFindAll _ _ _ _ _ depth -> depth
  CExitCount _ depth -> depth
  CExitTable _ -> 0
  CExitMinimize _ _ _ -> 0
  CStream _ _ _ _ depth _ _ _ -> depth
  CLabel _ next -> contDepth next
  CMinNode _ _ _ _ next -> contDepth next

-- Skip exhausted goal lists so that a tail call sees its caller's return.
dropEmpty :: Cont -> Cont
dropEmpty (CGoals [] _ _ _ next) = dropEmpty next
dropEmpty cont = cont

-- | Run a goal list. The continuation is materialised only where a call,
-- a choice point or a scope needs a value.
runGoals :: Machine -> [Goal] -> Int -> Int -> Int -> Cont -> IO Step
runGoals m [] _ _ _ next = run m next
runGoals m (goal : goals) base barrier depth next = do
  pending <- readReg (mStore m) rBOUND
  if pending > 0
    then reconciled m (CGoals (goal : goals) base barrier depth next)
    else step m goal goals base barrier depth next

-- | Feed the bindings recorded since the last goal boundary to the
-- constraint store and attributed-variable hooks, install what propagation
-- bound, then continue; a contradiction fails and a type error is raised here.
reconciled :: Machine -> Cont -> IO Step
reconciled m cont = do
  let s = mStore m
  addrs <- drainBound s
  watched <- readIORef (mWatched m)
  attrs <- readIORef (mAttrs m)
  let boundSet = IS.fromList addrs
      clpHits = IS.toList (IS.intersection watched boundSet)
      attrHits = if IM.null attrs then [] else [addr | addr <- IS.toList boundSet, IM.member addr attrs]
  if null clpHits && null attrHits
    then run' m cont
    else do
      unifyHooks <-
        if null attrHits
          then pure []
          else do
            writeIORef (mAttrs m) (foldl' (flip IM.delete) attrs attrHits)
            refreshCLPFlag m
            keyed <- forM attrHits $ \addr -> do
              ident <- cellId m addr
              valWord <- readCell s addr >>= deref s
              let mods = maybe Map.empty id (IM.lookup addr attrs)
              pure [((ident, modName), (modName ++ ".attr_unify_hook", attrVal, valWord)) | (modName, attrVal) <- Map.toAscList mods]
            pure (map snd (sortBy (comparing fst) (concat keyed)))
      if null clpHits
        then dispatchAttrHooks m unifyHooks cont
        else do
          changes <- forM clpHits $ \addr -> do
            ident <- cellId m addr
            value <- readCell s addr >>= exportFor m
            pure (ident, value)
          kernel <- constraintKernel m
          before <- Mutable.mark kernel
          result <- Mutable.applyBindings kernel changes
          acceptMutableWithHooks m kernel before result unifyHooks cont

-- | Dispatch attributed-variable hooks (unify and domain hooks) as normal
-- compiled calls ahead of @cont@.
dispatchAttrHooks :: Machine -> [(String, Word', Word')] -> Cont -> IO Step
dispatchAttrHooks m hooks cont = do
  let preds = cpPreds (mCore m)
      goals =
        [ GCall ref [PWord arg0, PWord arg1] Nothing
        | (hookName, arg0, arg1) <- hooks,
          Just ref <- [Map.lookup (hookName, 2) preds]
        ]
  case goals of
    [] -> run' m cont
    _ -> runGoals m goals 0 0 (contDepth cont) cont

-- | The name of a variable cell: query cells by position, others by their
-- stable name ('nameCell').
cellId :: Machine -> Int -> IO Int
cellId m addr
  | addr < cpQueryVars (mCore m) = pure addr
  | otherwise = nameCell (mStore m) addr

-- | Adopt a store returned by the reference: bind every variable it newly
-- bound (without recording those writes again) and refresh the watched
-- set. False when a propagated binding contradicts the heap.
installStore :: Machine -> IM.IntMap Term -> CLP.Store -> IO Bool
installStore m previous store = do
  let s = mStore m
      added = IM.toList (IM.difference (CLP.stSubst store) previous)
  importConstraints m store
  writeReg s rCLP 0
  ok <- installConstraintBindings m added
  cells' <- readIORef (mVarCells m)
  writeIORef (mWatched m) (IS.fromList [addr | v <- IS.toList (CLP.stWatched store), Just addr <- [IM.lookup v cells']])
  refreshCLPFlag m
  when ok (compactConstraints m)
  pure ok

acceptMutableWithHooks :: Machine -> Mutable.MutableStore -> Mutable.Mark -> Either SolveError Bool -> [(String, Word', Word')] -> Cont -> IO Step
acceptMutableWithHooks m kernel before result preHooks cont = case result of
  Left err -> raiseError m err
  Right False -> backtrack m
  Right True -> do
    (ok, postHooks) <- syncConstraintChangesWithHooks m kernel before
    if ok then dispatchAttrHooks m (preHooks ++ postHooks) cont else backtrack m

syncConstraintChangesWithHooks :: Machine -> Mutable.MutableStore -> Mutable.Mark -> IO (Bool, [(String, Word', Word')])
syncConstraintChangesWithHooks m kernel before = do
  changed <- Mutable.changesSince kernel before
  newlyWatched <- Mutable.watchedSince kernel before
  let s = mStore m
  writeReg s rCLP 0
  ok <- installConstraintBindings m changed
  cells' <- readIORef (mVarCells m)
  let added = IS.fromList [addr | ident <- IS.toList newlyWatched, Just addr <- [IM.lookup ident cells']]
  modifyIORef' (mWatched m) (`IS.union` added)
  attrs <- readIORef (mAttrs m)
  hooks <-
    if not ok || IM.null attrs
      then pure []
      else do
        -- Unify hooks for attributed cells that CLP(Z) propagation just bound.
        boundAttrEntries <- fmap concat . forM changed $ \(ident, _) ->
          case IM.lookup ident cells' of
            Just addr | Just mods <- IM.lookup addr attrs -> pure [(ident, addr, mods)]
            _ -> pure []
        attrsAfter <-
          if null boundAttrEntries
            then pure attrs
            else do
              let updated = foldl' (\acc (_, addr, _) -> IM.delete addr acc) attrs boundAttrEntries
              writeIORef (mAttrs m) updated
              pure updated
        unifyHooks <- fmap (map snd . sortBy (comparing fst) . concat) . forM boundAttrEntries $ \(ident, addr, mods) -> do
          valWord <- readCell s addr >>= deref s
          pure [((ident, modName), (modName ++ ".attr_unify_hook", attrVal, valWord)) | (modName, attrVal) <- Map.toAscList mods]
        -- Coalesced domain_hook for still-unbound attributed cells narrowed by CLP(Z).
        narrowed <- Mutable.narrowedSince kernel before
        domainHooks <-
          if IS.null narrowed || IM.null attrsAfter
            then pure []
            else fmap concat . forM (IS.toAscList narrowed) $ \ident ->
              case IM.lookup ident cells' of
                Just addr | Just mods <- IM.lookup addr attrsAfter -> do
                  w <- readCell s addr >>= deref s
                  if tagOf w == tagRef && valOf w == addr
                    then pure [(modName ++ ".domain_hook", attrVal, refWord addr) | (modName, attrVal) <- Map.toAscList mods]
                    else pure []
                _ -> pure []
        pure (unifyHooks ++ domainHooks)
  refreshCLPFlag m
  when ok (compactConstraints m)
  pure (ok, hooks)

installConstraintBindings :: Machine -> [(S.VarId, Term)] -> IO Bool
installConstraintBindings m = installBindings
  where
    s = mStore m
    installBindings [] = pure True
    installBindings ((v, term) : rest) = do
      cells' <- readIORef (mVarCells m)
      case IM.lookup v cells' of
        Nothing -> installBindings rest
        Just addr -> do
          w <- importKnown term
          cell <- readCell s addr
          ok <- unify s cell w
          when traceOn $ do
            shown <- exportFor m cell
            traceMsg ("  install " ++ show v ++ "@" ++ show addr ++ " := " ++ show term ++ " (cell held " ++ show shown ++ ") -> " ++ show ok)
          if ok then installBindings rest else pure False
    importKnown term = case term of
      Var v -> do
        known <- readIORef (mVarCells m)
        case IM.lookup v known of
          Just addr -> pure (refWord addr)
          Nothing -> do
            addr <- allocCells s 1
            nameCellAs s addr v
            modifyIORef' (mVarCells m) (IM.insert v addr)
            current <- readIORef (mCLP m)
            case current of
              Nothing -> pure ()
              Just (kernel, _) -> do
                watched <- Mutable.watched kernel
                when (IS.member v watched) (modifyIORef' (mWatched m) (IS.insert addr))
            pure (refWord addr)
      Compound f as -> do
        fid <- internFunctor (symbols s) f (length as)
        words' <- mapM importKnown as
        structureWord s (funWord fid (length as)) words'
      Atom name -> atmWord <$> internAtom (symbols s) name
      IntLit n -> numberWord s (NVInt n)
      FloatLit value -> numberWord s (NVFloat value)
      CharLit value -> pure (chrWord (fromEnum value))
      StrLit value -> box s (BStr value)

step :: Machine -> Goal -> [Goal] -> Int -> Int -> Int -> Cont -> IO Step
step = step'

goalName :: Goal -> String
goalName g = case g of
  GCall _ _ _ -> "call"; GTabled _ _ -> "tabled"; GCallFacts k _ -> "facts " ++ show k; GAssert _ -> "assert"
  GRetract _ -> "retract"; GRetractAll _ -> "retractall"; GMinimize _ _ -> "minimize"; GCallDyn _ _ _ -> "calldyn"
  GAnd _ -> "and"; GUnify _ _ -> "unify"; GEquiv _ _ -> "equiv"; GNeq _ _ -> "neq"; GIs _ _ _ -> "is"; GCmp _ _ _ _ _ -> "cmp"
  GTrue -> "true"; GFail -> "fail"; GCut -> "cut"; GOr _ _ -> "or"; GIf _ _ _ -> "if"; GNot _ -> "not"; GOnce _ -> "once"
  GAssoc {} -> "assoc"; GCount {} -> "count"; GFindAll _ _ _ -> "findall"; GCheck _ _ -> "check"; GNote _ -> "note"; GError _ -> "error"
  GLeaf n _ -> "leaf " ++ n; GPhrase _ _ -> "phrase"
  GUnsupported _ -> "unsupported"

step' :: Machine -> Goal -> [Goal] -> Int -> Int -> Int -> Cont -> IO Step
step' m goal goals base barrier depth next = case goal of
  GTrue -> continue
  GFail -> backtrack m
  GCut -> cutTo m barrier >> continue
  GAnd inner -> runGoals m (inner ++ goals) base barrier depth next
  GCall ref patterns trust -> do
    predicate <- readIORef ref
    buildArgs m base (pEvalArgs predicate) patterns 0
    pending <- arithData (mStore m)
    when (pending > 0) (normalizeArgs m (pEvalArgs predicate))
    let !cont = if null goals then next else CGoals goals base barrier depth next
        !callDepth = if null goals then contDepth next + 1 else depth + 1
    callPredicate m (if null goals then base else 0) callDepth predicate trust cont
  GTabled ref patterns -> do
    predicate <- readIORef ref
    buildArgs m base (pEvalArgs predicate) patterns 0
    pending <- arithData (mStore m)
    when (pending > 0) (normalizeArgs m (pEvalArgs predicate))
    callTabled m predicate (if null goals then next else CGoals goals base barrier depth next)
  GCallFacts key patterns -> do
    let !s = mStore m
        !arity = length patterns
        !cont = CGoals goals base barrier depth next
    factsSeq <- Map.findWithDefault Seq.empty key <$> readIORef (mDynamic m)
    if Seq.null factsSeq
      then backtrack m
      else do
        pending <- arithData s
        case (pending == 0, unwrapFindAllCont cont) of
          (True, Just (results, template, faBase, entryHeap)) ->
            drainDynamicFindAll m key factsSeq base patterns results template faBase entryHeap
          _ -> do
            let evals = dynamicEvalArgs m key
            buildArgs m base evals patterns 0
            when (pending > 0) (normalizeArgs m evals)
            saved <- saveArgs s arity
            consumeDynFacts m key factsSeq 0 saved arity cont
  GMinimize cost inner -> do
    let s = mStore m
    entryHeap <- heapTop s
    entryTrail <- trailTop s
    ref <- newIORef (Minimum entryHeap entryTrail Nothing)
    buffer <- newIORef []
    let rest = CGoals goals base barrier depth next
    sentinel <- pushChoice m (AltMinimize ref buffer rest)
    pushScope m (SBuffer buffer)
    runGoals m inner base (sentinel + 1) depth (CExitMinimize cost base ref)
  GAssert pattern -> do
    let !s = mStore m
        isImmTag t = t == tagInt || t == tagAtm || t == tagChr
    hBefore <- heapTop s
    pending <- arithData s
    case pattern of
      PStruct f [a0] | pending == 0 -> do
        w0 <- buildArg m base False a0 >>= deref s
        if isImmTag (tagOf w0)
          then do
            key@(name, _) <- functorName (symbols s) (funId f)
            if not (P.nameHasFlag (mProgram m) name S.FlagDynamic)
              then raiseError m (UserError (showPredKey key ++ " is not declared dynamic (add `" ++ name ++ " : dynamic.`)"))
              else do
                setHeapTop s hBefore
                let !entry = DFImm1 w0
                modifyIORef' (mDynamic m) (Map.alter (Just . maybe (Seq.singleton entry) (Seq.|> entry)) key)
                continue
          else generalAssert s hBefore
      PStruct f [a0, a1] | pending == 0 -> do
        w0 <- buildArg m base False a0 >>= deref s
        w1 <- buildArg m base False a1 >>= deref s
        if isImmTag (tagOf w0) && isImmTag (tagOf w1)
          then do
            key@(name, _) <- functorName (symbols s) (funId f)
            if not (P.nameHasFlag (mProgram m) name S.FlagDynamic)
              then raiseError m (UserError (showPredKey key ++ " is not declared dynamic (add `" ++ name ++ " : dynamic.`)"))
              else do
                setHeapTop s hBefore
                let !entry = DFImm2 w0 w1
                modifyIORef' (mDynamic m) (Map.alter (Just . maybe (Seq.singleton entry) (Seq.|> entry)) key)
                continue
          else generalAssert s hBefore
      _ -> generalAssert s hBefore
    where
      generalAssert s hBefore = do
        word <- buildArg m base False pattern
        fact <- exportFor m word
        case S.functorOf fact of
          Nothing -> raiseError m (TypeError "callable fact" fact)
          Just key@(name, _)
            | not (P.nameHasFlag (mProgram m) name S.FlagDynamic) ->
                raiseError m (UserError (showPredKey key ++ " is not declared dynamic (add `" ++ name ++ " : dynamic.`)"))
            | otherwise -> do
                let (canon, vs) = canonicalize emptySubst fact
                    !entry = DFTerm canon (length vs)
                when (null vs) (setHeapTop s hBefore)
                modifyIORef' (mDynamic m) (Map.alter (Just . maybe (Seq.singleton entry) (Seq.|> entry)) key)
                continue
  GRetract pattern -> do
    let s = mStore m
    word <- buildArg m base False pattern
    shown <- exportFor m word
    case S.functorOf shown of
      Nothing -> raiseError m (TypeError "callable fact" shown)
      Just key -> do
        rawFacts <- toList . Map.findWithDefault Seq.empty key <$> readIORef (mDynamic m)
        facts <- mapM (dynFactToTerm m key) rawFacts
        saved <- reserveCells s 1
        writeCell s saved word
        retractFacts m [(i, fact, n) | (i, (fact, n)) <- zip [0 ..] facts] key saved (CGoals goals base barrier depth next)
  GRetractAll pattern -> do
    word <- buildArg m base False pattern
    shown <- exportFor m word
    case S.functorOf shown of
      Nothing -> raiseError m (TypeError "callable fact" shown)
      Just key -> do
        fresh <- freshId (mStore m)
        rawFacts <- toList . Map.findWithDefault Seq.empty key <$> readIORef (mDynamic m)
        facts <- mapM (dynFactToTerm m key) rawFacts
        let keep = [df | (df, (canon, _)) <- zip rawFacts facts, Nothing <- [unifyPlain emptySubst shown (instantiate fresh canon)]]
        modifyIORef' (mDynamic m) (Map.insert key (Seq.fromList keep))
        continue
  GCallDyn direct callable extra -> do
    word <- buildArg m base False callable
    -- A closure naming an ordinary user predicate is called directly, like
    -- a static call: its arguments and the extra ones go straight into the
    -- argument registers, with no exported goal to compile.
    target <- directTarget m word (length extra)
    case target of
      -- Exactly the goal a static call compiles to, placed first in the
      -- caller's goal list: the closure's arguments are constants here.
      Just (ref, closureArgs) ->
        runGoals m (GCall ref (map PWord closureArgs ++ extra) Nothing : goals) base barrier depth next
      Nothing -> callDynamicGoal m direct word extra goals base barrier depth next
  GPhrase nt l -> do
    ntWord <- buildArg m base False nt
    lWord <- buildArg m base False l >>= deref (mStore m)
    input <- if tagOf lWord == tagBox
      then do
        value <- boxed (mStore m) lWord
        case value of
          BStr str -> charListWord m str
          _ -> pure lWord
      else pure lWord
    aliases <- newIORef IM.empty
    goal <- phraseTerm m aliases ntWord input
    runDynamic m aliases [goal] [] depth (CGoals goals base barrier depth next)
  -- Comparing two ground terms needs no variable identities: order them
  -- here with the toolkit's own standard order and unify the answer.
  GLeaf "compare" [po, pa, pb] -> do
    let s = mStore m
    wa <- buildArg m base False pa >>= deref s
    wb <- buildArg m base False pb >>= deref s
    let answer ordering = do
          let name = case ordering of LT -> "lt"; EQ -> "eq"; GT -> "gt"
          atom <- atmWord <$> internAtom (symbols s) name
          wo <- buildArg m base False po
          ok <- unify s wo atom
          if ok then continue else backtrack m
    if tagOf wa == tagInt && tagOf wb == tagInt
      then answer (compare (valOf wa) (valOf wb))
      else if tagOf wa == tagChr && tagOf wb == tagChr
        then answer (compare (valOf wa) (valOf wb))
        else do
          ga <- isGroundWord s wa
          gb <- isGroundWord s wb
          if ga && gb
            then do
              ta <- exportTerm s wa
              tb <- exportTerm s wb
              answer (compareTerms ta tb)
            else do
              args <- mapM (\w -> exportFor m w) =<< sequence [buildArg m base False po, pure wa, pure wb]
              delegate m (Compound "compare" args) (CGoals goals base barrier depth next)
  -- Integers from Lo to Hi: a choice holds the next one, so enumerating
  -- is one unification per answer. Non-integer bounds take the general
  -- path, which reports the error.
  GLeaf "std_native_between" [plo, phi, px] -> do
    let s = mStore m
    lo <- buildArg m base False plo >>= integerOf m
    hi <- buildArg m base False phi >>= integerOf m
    case (lo, hi) of
      (Just l, Just h) -> do
        wx <- buildArg m base False px >>= deref s
        counted <- case unwrapCountCont (CGoals goals base barrier depth next) of
          Just results | tagOf wx == tagRef -> do
            constraints <- readIORef (mCLP m)
            if isNothing constraints
              then do
                modifyIORef' results (\ !count -> count + max 0 (h-l+1))
                pure True
              else pure False
          _ -> pure False
        if counted then backtrack m else if tagOf wx == tagRef
          then if l > h then backtrack m else do
            when (l < h) $ do
              saved <- reserveCells s 1
              writeCell s saved wx
              () <$ pushChoice m (AltBetween (l + 1) h saved (CGoals goals base barrier depth next))
            number <- numberWord s (NVInt l)
            ok <- unify s wx number
            if ok then continue else backtrack m
          else do
            v <- integerOf m wx
            case v of
              Just x | l <= x && x <= h -> continue
              _ -> backtrack m
      _ -> do
        args <- mapM (\p -> buildArg m base False p >>= exportFor m) [plo, phi, px]
        delegate m (Compound "std_native_between" args) (CGoals goals base barrier depth next)
  -- Sorting a proper list of ground terms needs no variable identities:
  -- sort the heap words here by the toolkit's order and keep the elements
  -- themselves. Anything else (and every error) takes the general path.
  GLeaf name patterns | name `elem` ["std_native_msort", "std_native_sort", "std_native_sort_by"] -> do
    words' <- mapM (buildArg m base False) patterns
    sorted <- nativeSort m name words'
    case sorted of
      Just (out, result) -> do
        ok <- unify (mStore m) out result
        if ok then continue else backtrack m
      Nothing -> do
        args <- mapM (exportFor m) words'
        delegate m (Compound name args) (CGoals goals base barrier depth next)
  GLeaf "functor" [pt, pn, pa] -> do
    let s = mStore m
    wt <- buildArg m base False pt >>= deref s
    wn <- buildArg m base False pn >>= deref s
    wa <- buildArg m base False pa >>= deref s
    let fallback = do
          args <- mapM (exportFor m) [wt, wn, wa]
          delegate m (Compound "functor" args) (CGoals goals base barrier depth next)
    if tagOf wt == tagStr
      then do
        f <- readCell s (valOf wt)
        let arity = funArity f
        if funKey f == cpCons (mCore m) || arity <= 0
          then fallback
          else do
            (fname, _) <- functorName (symbols s) (funId f)
            atom <- atmWord <$> internAtom (symbols s) fname
            ok1 <- unify s wn atom
            if not ok1
              then backtrack m
              else do
                ok2 <- unify s wa (intWord arity)
                if ok2 then continue else backtrack m
      else if tagOf wt == tagRef && tagOf wn == tagAtm && tagOf wa == tagInt && valOf wa > 0
        then do
          fname <- atomName (symbols s) (valOf wn)
          if fname == "cons" || fname == "nil"
            then fallback
            else do
              let arity = valOf wa
              fid <- internFunctor (symbols s) fname arity
              addr <- reserveCells s (arity + 1)
              writeCell s addr (funWord fid arity)
              forM_ [1 .. arity] $ \i -> writeCell s (addr + i) (refWord (addr + i))
              ok <- unify s wt (strWord addr)
              if ok then continue else backtrack m
        else fallback
  GLeaf "arg" [pi, pt, pa] -> do
    let s = mStore m
    wi <- buildArg m base False pi >>= deref s
    wt <- buildArg m base False pt >>= deref s
    wa <- buildArg m base False pa >>= deref s
    if tagOf wi == tagInt && tagOf wt == tagStr
      then do
        f <- readCell s (valOf wt)
        let idx = valOf wi
            arity = funArity f
        if funKey f /= cpCons (mCore m) && idx >= 1 && idx <= arity
          then do
            argW <- readCell s (valOf wt + idx)
            ok <- unify s wa argW
            if ok then continue else backtrack m
          else do
            args <- mapM (exportFor m) [wi, wt, wa]
            delegate m (Compound "arg" args) (CGoals goals base barrier depth next)
      else do
        args <- mapM (exportFor m) [wi, wt, wa]
        delegate m (Compound "arg" args) (CGoals goals base barrier depth next)
  GLeaf "put_attr" [pv, pm, pval] -> do
    let s = mStore m
    wv <- buildArg m base False pv >>= deref s
    wm <- buildArg m base False pm >>= deref s
    wval <- buildArg m base False pval >>= deref s
    if tagOf wm == tagAtm
      then do
        modName <- atomName (symbols s) (valOf wm)
        if modName == "clpz"
          then raiseError m (UserError "clpz is a built-in read-only attribute module; use `in` and `#=` constraints instead of put_attr")
          else if tagOf wv == tagRef
            then do
              modifyIORef' (mAttrs m) (IM.alter (Just . maybe (Map.singleton modName wval) (Map.insert modName wval)) (valOf wv))
              refreshCLPFlag m
              continue
            else do
              tm <- exportFor m wm
              raiseError m (TypeError "unbound variable and attribute module atom" tm)
      else do
        tm <- exportFor m wm
        raiseError m (TypeError "unbound variable and attribute module atom" tm)
  GLeaf "get_attr" [pv, pm, pval] -> do
    let s = mStore m
    wv <- buildArg m base False pv >>= deref s
    wm <- buildArg m base False pm >>= deref s
    wval <- buildArg m base False pval
    if tagOf wv == tagRef && tagOf wm == tagAtm
      then do
        modName <- atomName (symbols s) (valOf wm)
        if modName == "clpz"
          then do
            current <- readIORef (mCLP m)
            case current of
              Nothing -> backtrack m
              Just (kernel, _) -> do
                ident <- cellId m (valOf wv)
                dom <- Mutable.attributeDomain kernel ident
                case dom of
                  Nothing -> backtrack m
                  Just d -> do
                    tbl <- newIORef IM.empty
                    dw <- importTermWords s tbl (CLP.domainToTerm d)
                    ok <- unify s wval dw
                    if ok then continue else backtrack m
          else do
            attrs <- readIORef (mAttrs m)
            case IM.lookup (valOf wv) attrs >>= Map.lookup modName of
              Nothing -> backtrack m
              Just stored -> do
                ok <- unify s wval stored
                if ok then continue else backtrack m
      else backtrack m
  GLeaf "del_attr" [pv, pm] -> do
    let s = mStore m
    wv <- buildArg m base False pv >>= deref s
    wm <- buildArg m base False pm >>= deref s
    if tagOf wm == tagAtm
      then do
        modName <- atomName (symbols s) (valOf wm)
        if modName == "clpz"
          then raiseError m (UserError "clpz is a built-in read-only attribute module; del_attr is not supported on clpz")
          else if tagOf wv == tagRef
            then do
              let removeMod Nothing = Nothing
                  removeMod (Just mods) =
                    let mods' = Map.delete modName mods
                     in if Map.null mods' then Nothing else Just mods'
              modifyIORef' (mAttrs m) (IM.alter removeMod (valOf wv))
              refreshCLPFlag m
              continue
            else do
              tm <- exportFor m wm
              raiseError m (TypeError "unbound variable and attribute module atom" tm)
      else do
        tm <- exportFor m wm
        raiseError m (TypeError "unbound variable and attribute module atom" tm)
  GLeaf "clpz.attribute_goals" [pv, pg, pt] -> do
    let s = mStore m
    wv <- buildArg m base False pv >>= deref s
    wg <- buildArg m base False pg
    wt <- buildArg m base False pt
    domM <-
      if tagOf wv == tagRef
        then readIORef (mCLP m) >>= maybe (pure Nothing) (\(kernel, _) -> cellId m (valOf wv) >>= Mutable.domainOf kernel)
        else pure Nothing
    case domM of
      Just d -> do
        tbl <- newIORef IM.empty
        dw <- importTermWords s tbl (CLP.domainToTerm d)
        inKey <- internFunctor (symbols s) "in" 2
        inWord <- structure2 s (funWord inKey 2) wv dw
        consW <- structure2 s (cpCons (mCore m)) inWord wt
        ok <- unify s wg consW
        if ok then continue else backtrack m
      Nothing -> do
        ok <- unify s wg wt
        if ok then continue else backtrack m
  GLeaf "copy_term" [psrc, ptgt] -> do
    let s = mStore m
    wsrc <- buildArg m base False psrc
    wtgt <- buildArg m base False ptgt
    attrs <- readIORef (mAttrs m)
    copied <- if IM.null attrs then nativeCopyWord s wsrc else nativeCopyWordWithAttrs m wsrc
    ok <- unify s wtgt copied
    if ok then continue else backtrack m
  GLeaf "copy_term_nat" [psrc, ptgt] -> do
    let s = mStore m
    wsrc <- buildArg m base False psrc
    wtgt <- buildArg m base False ptgt
    copied <- nativeCopyWord s wsrc
    ok <- unify s wtgt copied
    if ok then continue else backtrack m
  GLeaf "term_variables" [pt, pvs] -> do
    let s = mStore m
    wt <- buildArg m base False pt
    wvs <- buildArg m base False pvs
    vars <- nativeTermVars s wt
    list <- foldM (\tl v -> structure2 s (cpCons (mCore m)) v tl) (cpNil (mCore m)) (reverse vars)
    ok <- unify s wvs list
    if ok then continue else backtrack m
  GLeaf name patterns -> do
    args <- mapM (\p -> buildArg m base False p >>= exportFor m) patterns
    delegate m (Compound name args) (CGoals goals base barrier depth next)
  GUnify a b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    ok <- unify (mStore m) wa wb
    if ok then continue else backtrack m
  GEquiv a b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    ok <- equiv (mStore m) wa wb
    if ok then continue else backtrack m
  GNeq a b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    ga <- isGroundWord (mStore m) wa
    gb <- isGroundWord (mStore m) wb
    if ga && gb
      then do
        same <- equiv (mStore m) wa wb
        if same then backtrack m else continue
      else case Map.lookup ("coroutine.std_coroutine_dif", 2) (cpPreds (mCore m)) of
        Just ref -> runGoals m (GCall ref [PWord wa, PWord wb] Nothing : goals) base barrier depth next
        Nothing -> do
          ta <- exportFor m wa
          tb <- exportFor m wb
          delegate m (Compound "neq" [ta, tb]) (CGoals goals base barrier depth next)
  -- The store is taken once: a selector thunk per use was allocated here.
  GIs target expr plan -> case plan of
    PlanNone -> do
      fast <- evalFast m base expr
      if fast
        then do
          quick <- readReg st rVAL
          bindQuick quick
        else general
    _ -> do
      quick <- runPlan st base plan
      if quick /= planMiss then bindQuick quick else general
    where
      !st = mStore m
      noSlotStats = case mSlotStats m of { Nothing -> True; Just _ -> False }
      bindQuick quick = case target of
        PFirst i | base > 0 -> do
          writeCell st (base + i) (intWord quick)
          when (null goals && noSlotStats && frameDead base next) (tryReclaimFrame st base)
          continue
        _ -> do
          wt <- numericTarget m base target
          ok <- unify st wt (intWord quick)
          if ok
            then do
              when (null goals && base > 0 && noSlotStats && frameDead base next) (tryReclaimFrame st base)
              continue
            else backtrack m
      general = do
        value <- evalExpr m base expr
        case value of
          Left err -> raiseError m err
          Right Nothing -> do
            shown <- exprTerm m base expr
            raiseError m (InstantiationError shown)
          Right (Just number) -> do
            wt <- numericTarget m base target
            wv <- numberWord st number
            ok <- unify st wt wv
            if ok then continue else backtrack m
  GCmp op a b pa pb -> case () of
    _
      | planned pa && planned pb -> do
          qa <- runPlan st base pa
          qb <- if qa /= planMiss then runPlan st base pb else pure planMiss
          if qb /= planMiss
            then if cmpAccepts op (compare qa qb) then continue else backtrack m
            else general
      | otherwise -> do
          fa <- evalFast m base a
          qa <- readReg st rVAL
          fb <- if fa then evalFast m base b else pure False
          qb <- readReg st rVAL
          if fb
            then if cmpAccepts op (compare qa qb) then continue else backtrack m
            else general
    where
      !st = mStore m
      planned PlanNone = False
      planned _ = True
      general = do
        outcome <- compareGoal m base a b
        case outcome of
          Left err -> raiseError m err
          Right ordering -> if cmpAccepts op ordering then continue else backtrack m
  GOr left right -> do
    let rest = CGoals goals base barrier depth next
    _ <- pushChoice m (AltGoals right base barrier depth rest)
    runGoals m left base barrier depth rest
  GIf condition thenGoals elseGoals -> do
    let rest = CGoals goals base barrier depth next
    decided <- case condition of
      [test] -> quickTest m base test
      _ -> pure Nothing
    case decided of
      -- A test that binds nothing, raises nothing and has one answer at
      -- most is decided here: no choice point, scope or counter.
      Just True -> runGoals m thenGoals base barrier depth rest
      Just False -> case elseGoals of
        Just gs -> runGoals m gs base barrier depth rest
        Nothing -> backtrack m
      Nothing -> generalIf rest
    where
     generalIf rest = do
      counter <- newIORef 0
      sentinel <- pushChoice m (AltIf counter (fmap (\gs -> (gs, base, barrier, depth)) elseGoals) rest)
      pushScope m (SCount counter)
      runGoals m condition base (sentinel + 1) depth (CExitIf sentinel thenGoals base barrier depth rest)
  GOnce inner -> step m (GIf inner [] Nothing) goals base barrier depth next
  GNot inner -> do
    flag <- newIORef False
    buffer <- newIORef []
    let rest = CGoals goals base barrier depth next
    sentinel <- pushChoice m (AltNot flag buffer rest)
    pushScope m (SBuffer buffer)
    runGoals m inner base (sentinel + 1) depth (CExitNot sentinel flag depth)
  GAssoc insert patterns fallback -> do
    words' <- mapM (buildArg m base False) patterns
    result <- NativeAssoc.nativeAssoc (mStore m) insert words'
    case result of
      Nothing -> runGoals m fallback base barrier depth (CGoals goals base barrier depth next)
      Just Nothing -> backtrack m
      Just (Just value) -> do
        ok <- unify (mStore m) (last words') value
        if ok then continue else backtrack m
  GCount inner target fallback -> do
    word <- buildArg m base False target >>= deref (mStore m)
    integer <- integerOf m word
    if tagOf word /= tagRef && integer == Nothing
      then runGoals m fallback base barrier depth (CGoals goals base barrier depth next)
      else do
        results <- newIORef 0
        buffer <- newIORef []
        let rest = CGoals goals base barrier depth next
        sentinel <- pushChoice m (AltCount results buffer target base depth rest)
        pushScope m (SBuffer buffer)
        runGoals m inner base (sentinel + 1) depth (CExitCount results depth)
  GFindAll template inner target -> do
    results <- newIORef []
    buffer <- newIORef []
    -- The template's variables exist before the findall, as they do in the
    -- reference's renamed clause: give unbound activation slots their
    -- stable cells now, below the entry mark, so every solution shares
    -- them instead of copying a cell promoted inside one branch.
    when (base > 0) (stabilize (mStore m) base template)
    entryHeap <- heapTop (mStore m)
    let rest = CGoals goals base barrier depth next
    sentinel <- pushChoice m (AltFindAll results buffer target base depth rest)
    pushScope m (SBuffer buffer)
    runGoals m inner base (sentinel + 1) depth (CExitFindAll sentinel results template base entryHeap depth)
  GCheck check pattern -> do
    word <- buildArg m base False pattern
    ok <- typeCheck m check word
    if ok then continue else backtrack m
  GNote pattern -> do
    word <- buildArg m base False pattern
    term <- exportFor m word
    hPutStrLn stderr ("note: " ++ showValue term)
    continue
  GError err -> raiseError m err
  GUnsupported term -> pure (Abandon ("unsupported goal " ++ show term))
  where
    continue = runGoals m goals base barrier depth next

-- | Give an activation slot named by a pattern its stable cell if it is
-- still an unbound local (see 'operandAt').
stabilize :: Store -> Int -> Pattern -> IO ()
stabilize s base pattern = case pattern of
  PSlot k -> () <$ operandAt s base k
  PStruct _ children -> mapM_ (stabilize s base) children
  PArith _ _ children -> mapM_ (stabilize s base) children
  _ -> pure ()

-- | Run goal terms whose variables are the alias table's words, in a fresh
-- activation block aliasing those words; extra compiled goals run after
-- them in the same block. Cuts stay local.
-- | An integer word (immediate or boxed), or Nothing.
-- | Structural copy on the heap, sharing ground subterms in O(1).
nativeCopyWord :: Store -> Word' -> IO Word'
nativeCopyWord s word0 = do
  tableRef <- newIORef IM.empty
  let go w0 = do
        w <- deref s w0
        case tagOf w of
          t | t == tagRef -> do
                tbl <- readIORef tableRef
                case IM.lookup (valOf w) tbl of
                  Just addr -> pure (refWord addr)
                  Nothing -> do
                    addr <- allocCells s 1
                    writeIORef tableRef (IM.insert (valOf w) addr tbl)
                    pure (refWord addr)
            | t == tagStr -> do
                g <- isGroundWord s w
                if g
                  then pure w
                  else do
                    f <- readCell s (valOf w)
                    let n = funArity f
                    children <- forM [1 .. n] $ \i -> readCell s (valOf w + i) >>= go
                    structureWord s (funKey f) children
            | otherwise -> pure w
  go word0

-- | Structural copy on the heap that also copies reachable attributes from
-- @mAttrs@ onto the freshly allocated copied variable cells.
nativeCopyWordWithAttrs :: Machine -> Word' -> IO Word'
nativeCopyWordWithAttrs m word0 = do
  let s = mStore m
  attrs0 <- readIORef (mAttrs m)
  tableRef <- newIORef IM.empty
  pendingRef <- newIORef []
  let go w0 = do
        w <- deref s w0
        case tagOf w of
          t | t == tagRef -> do
                let oldAddr = valOf w
                tbl <- readIORef tableRef
                case IM.lookup oldAddr tbl of
                  Just newAddr -> pure (refWord newAddr)
                  Nothing -> do
                    newAddr <- allocCells s 1
                    writeIORef tableRef (IM.insert oldAddr newAddr tbl)
                    when (IM.member oldAddr attrs0) $ modifyIORef' pendingRef ((oldAddr, newAddr) :)
                    pure (refWord newAddr)
            | t == tagStr -> do
                g <- isGroundWord s w
                if g
                  then pure w
                  else do
                    f <- readCell s (valOf w)
                    let n = funArity f
                    children <- forM [1 .. n] $ \i -> readCell s (valOf w + i) >>= go
                    structureWord s (funKey f) children
            | otherwise -> pure w
      drainPending = do
        pend <- readIORef pendingRef
        unless (null pend) $ do
          writeIORef pendingRef []
          forM_ (reverse pend) $ \(oldAddr, newAddr) ->
            case IM.lookup oldAddr attrs0 of
              Nothing -> pure ()
              Just mods -> do
                mods' <- Map.traverseWithKey (\_ valW -> go valW) mods
                modifyIORef' (mAttrs m) (IM.insert newAddr mods')
          drainPending
  copied <- go word0
  drainPending
  refreshCLPFlag m
  pure copied

-- | Unique unbound variables of a term in left-to-right order, skipping ground subterms in O(1).
nativeTermVars :: Store -> Word' -> IO [Word']
nativeTermVars s word0 = do
  seenRef <- newIORef IS.empty
  accRef <- newIORef []
  let go w0 = do
        w <- deref s w0
        case tagOf w of
          t | t == tagRef -> do
                seen <- readIORef seenRef
                let a = valOf w
                unless (IS.member a seen) $ do
                  writeIORef seenRef (IS.insert a seen)
                  modifyIORef' accRef (w :)
            | t == tagStr -> do
                g <- isGroundWord s w
                unless g $ do
                  f <- readCell s (valOf w)
                  forM_ [1 .. funArity f] $ \i -> readCell s (valOf w + i) >>= go
            | otherwise -> pure ()
  go word0
  reverse <$> readIORef accRef

integerOf :: Machine -> Word' -> IO (Maybe Integer)
integerOf m w0 = do
  let s = mStore m
  w <- deref s w0
  if tagOf w == tagInt then pure (Just (toInteger (valOf w)))
    else if tagOf w == tagBox then do
      value <- boxed s w
      pure (case value of BInt n -> Just n; _ -> Nothing)
    else pure Nothing

-- | The ground case of the toolkit sorts ('Infera.TermToolkit'): the output
-- word and the sorted list, or Nothing for the general path.
nativeSort :: Machine -> String -> [Word'] -> IO (Maybe (Word', Word'))
nativeSort m name args = case (name, args) of
  ("std_native_msort", [xs, out]) -> withList xs $ \ws -> smallInts ws >>= \case
    Just sorted -> Just <$> finish out sorted
    Nothing -> keyed ws (pure . Just) >>= mapM (\d -> finish out (map snd (sortBy cmpUp d)))
  ("std_native_sort", [xs, out]) -> withList xs $ \ws -> smallInts ws >>= \case
    Just sorted -> Just <$> finish out [first | first:_ <- groupBy (==) sorted]
    Nothing -> keyed ws (pure . Just) >>= mapM (\d -> finish out (map snd (firsts (sortBy cmpUp d))))
  ("std_native_sort_by", [fieldW, orderW, xs, out]) -> do
    field <- deref s fieldW
    order <- deref s orderW
    orderName <- if tagOf order == tagAtm then Just <$> atomName (symbols s) (valOf order) else pure Nothing
    case orderName of
      Just o | tagOf field == tagInt, valOf field >= 0, o `elem` ["lt", "lte", "gt", "gte"] ->
        withList xs $ \ws -> do
          decorated <- keyed ws (keyOf (valOf field))
          let cmp = if o `elem` ["gt", "gte"] then flip cmpUp else cmpUp
              pick d = if o `elem` ["lt", "gt"] then firsts d else d
          mapM (\d -> finish out (map snd (pick (sortBy cmp d)))) decorated
      _ -> pure Nothing
  _ -> pure Nothing
  where
    s = mStore m
    cmpUp (a, _) (b, _) = compareTerms a b
    firsts d = [x | x : _ <- groupBy (\(a, _) (b, _) -> compareTerms a b == EQ) d]
    withList xs k = do
      ws <- listElements xs
      case ws of
        Just elements -> do
          ground <- if all (\w -> tagOf w == tagInt) elements
            then pure True else and <$> mapM (isGroundWord s) elements
          if ground then k elements else pure Nothing
        Nothing -> pure Nothing
    -- Immediate integer words preserve signed numeric order. Sorting the
    -- words avoids an IntMap node/count pair per distinct value; equal
    -- integers are identical words, so no source identity is lost.
    smallInts ws = if all (\w -> tagOf w == tagInt) ws
      then Just <$> sortImmediateWords ws else pure Nothing
    -- Every element's key, exported once; Nothing when a key is missing.
    -- Immediate integers are their own terms, without an export.
    keyed ws key = fmap sequence . forM ws $ \w -> do
      k <- key w
      case k of
        Just kw -> do
          d <- deref s kw
          if tagOf d == tagInt
            then pure (Just (S.IntLit (toInteger (valOf d)), w))
            else (\t -> Just (t, w)) <$> exportTerm s kw
        Nothing -> pure Nothing
    keyOf 0 w = pure (Just w)
    keyOf n w = do
      d <- deref s w
      if tagOf d /= tagStr then pure Nothing else do
        f <- readCell s (valOf d)
        if funKey f == cpCons (mCore m) || n > funArity f then pure Nothing
          else Just <$> readCell s (valOf d + n)
    listElements w0 = do
      w <- deref s w0
      if w == cpNil (mCore m) then pure (Just []) else
        if tagOf w /= tagStr then pure Nothing else do
          f <- readCell s (valOf w)
          if funKey f /= cpCons (mCore m) then pure Nothing else do
            hd <- readCell s (valOf w + 1) >>= deref s
            rest <- readCell s (valOf w + 2) >>= listElements
            pure ((hd :) <$> rest)
    finish out ws = do
      list <- foldM (\tl x -> structure s (cpCons (mCore m)) [x, tl]) (cpNil (mCore m)) (reverse ws)
      pure (out, list)

-- Immediate integers are ordered by their signed tagged words. Use stable
-- byte radix passes in unboxed buffers for large lists; the most significant
-- byte flips the sign bit so negatives sort before nonnegative values.
sortImmediateWords :: [Word'] -> IO [Word']
sortImmediateWords words'
  | n < 64 = pure (sort words')
  | otherwise = do
      source <- newArray_ (0,n-1) :: IO (IOUArray Int Int)
      target <- newArray_ (0,n-1) :: IO (IOUArray Int Int)
      counts <- newArray (0,255) 0 :: IO (IOUArray Int Int)
      let fill !_ [] = pure ()
          fill !i (w:ws) = unsafeWrite source i w >> fill (i+1) ws
          bytes = finiteBitSize (0::Int) `div` 8
          bucket pass word = ((word `shiftR` (8*pass)) .&. 255) `xor` (if pass == bytes-1 then 128 else 0)
          pass !index from to
            | index == bytes = mapM (unsafeRead from) [0..n-1]
            | otherwise = do
                forM_ [0..255] $ \i -> unsafeWrite counts i 0
                let histogram !i | i == n = pure ()
                                 | otherwise = do
                      w <- unsafeRead from i
                      let b=bucket index w
                      c <- unsafeRead counts b
                      unsafeWrite counts b (c+1)
                      histogram (i+1)
                    offsets !i !total | i == 256 = pure ()
                                      | otherwise = do
                      c <- unsafeRead counts i
                      unsafeWrite counts i total
                      offsets (i+1) (total+c)
                    distribute !i | i == n = pure ()
                                  | otherwise = do
                      w <- unsafeRead from i
                      let b=bucket index w
                      offset <- unsafeRead counts b
                      unsafeWrite to offset w
                      unsafeWrite counts b (offset+1)
                      distribute (i+1)
                histogram 0
                offsets 0 0
                distribute 0
                pass (index+1) to from
      fill 0 words'
      pass 0 source target
  where n=length words'

-- | The general dynamic call: export the goal, compile it, run it.
callDynamicGoal :: Machine -> Bool -> Word' -> [Pattern] -> [Goal] -> Int -> Int -> Int -> Cont -> IO Step
callDynamicGoal m direct word extra goals base barrier depth next = do
    aliases <- newIORef IM.empty
    extraTerms <- mapM (\p -> buildArg m base False p >>= exportGoal m aliases) extra
    goalTerm <- exportGoal m aliases word
    let goalWith = case goalTerm of
          Atom f | null extraTerms -> Atom f
          Atom f -> Compound f extraTerms
          Compound f as -> Compound f (as ++ extraTerms)
          other -> other
    case goalWith of
      Var _ | direct -> exportFor m word >>= raiseError m . InstantiationError
      _ | not (S.isCallable goalWith) -> do
            shown <- exportFor m word
            raiseError m (TypeError "callable" shown)
        | otherwise -> do
            runDynamic m aliases [goalWith] [] depth (CGoals goals base barrier depth next)

-- | The user predicate a dynamic call names, with the closure's own
-- arguments, when the call can go to it directly: the goal reaches an
-- ordinary user call ('plainUserCall') of a compiled predicate that is
-- neither tabled nor dynamic. Anything else takes 'callDynamicGoal'.
directTarget :: Machine -> Word' -> Int -> IO (Maybe (PredRef, [Word']))
directTarget m word0 extra = do
  let s = mStore m
      syms = symbols s
  w <- deref s word0
  closure <-
    if tagOf w == tagAtm
      then pure (Just (negate (valOf w) - 1, [], atomName syms (valOf w)))
      else if tagOf w == tagStr
        then do
          f <- readCell s (valOf w)
          args <- forM [1 .. funArity f] $ \i -> readCell s (valOf w + i)
          pure (Just (funKey f, args, fst <$> functorName syms (funId f)))
        else pure Nothing
  case closure of
    Nothing -> pure Nothing
    Just (key, args, nameOf) -> do
      cache <- readIORef (mDirectCalls m)
      decided <- case Map.lookup (key, extra) cache of
        Just known -> pure known
        Nothing -> do
          name <- nameOf
          let arity = length args + extra
              eligible = plainUserCall name arity
                && not (P.nameHasFlag (mProgram m) name S.FlagDynamic)
                && maybe True (not . P.predIsTabled (mProgram m)) (P.lookupPredOrDefault (name, arity) (mProgram m))
              known = if eligible then Map.lookup (name, arity) (cpPreds (mCore m)) else Nothing
          modifyIORef' (mDirectCalls m) (Map.insert (key, extra) known)
          pure known
      pure ((\ref -> (ref, args)) <$> decided)

runDynamic :: Machine -> IORef (IM.IntMap Word') -> [Term] -> [Goal] -> Int -> Cont -> IO Step
runDynamic m aliases terms extra depth cont = do
  compiled <- mapM (compileGoalTerm (symbols (mStore m)) (mProgram m) (cpPreds (mCore m))) terms
  table <- readIORef aliases
  let s = mStore m
  block <- allocSlots s (max 1 (IM.size table))
  forM_ (IM.toList table) $ \(v, w) -> writeCell s (block + v) w
  height <- choiceTop m
  runGoals m (compiled ++ extra) block height depth cont

-- | The goal that runs a DCG non-terminal between an input and @nil@.
phraseTerm :: Machine -> IORef (IM.IntMap Word') -> Word' -> Word' -> IO Term
phraseTerm m aliases ntWord input = do
  nt <- exportGoal m aliases ntWord
  table <- readIORef aliases
  let inputId = IM.size table
  writeIORef aliases (IM.insert inputId input table)
  let s0 = Var inputId
      end = Atom "nil"
  pure $ case nt of
    Atom f -> Compound f [s0, end]
    Compound f as -> Compound f (as ++ [s0, end])
    other -> Compound "call" [other, s0, end]

charListWord :: Machine -> String -> IO Word'
charListWord m str =
  foldM (\tl c -> structure (mStore m) (cpCons (mCore m)) [chrWord (fromEnum c), tl]) (cpNil (mCore m)) (reverse str)

-- | Run a goal on the reference engine with the current store and adopt
-- each solution's store and bindings; later solutions wait in a choice
-- point. Variables are exported with their stable names, so store state
-- stays consistent across goals.
delegate :: Machine -> Term -> Cont -> IO Step
delegate m goal cont = case goal of
  Compound name args | mutableBuiltin name args -> do
    kernel <- constraintKernel m
    case NativeConstraint.postMutable kernel name args of
      Nothing -> delegateReference m goal cont
      Just action -> do
        before <- Mutable.mark kernel
        result <- action
        acceptMutableWithHooks m kernel before result [] cont
  Compound "label" [list] -> label list
  -- minimize Cost (label Vs), compiled to branch and bound ('compileGoal').
  Compound "$label_min" [cost, list] -> do
    kernel <- constraintKernel m
    checked <- NativeConstraint.minimumVariablesMutable kernel list
    case checked of
      Left err -> raiseError m err
      Right variables -> nativeMinimum m cost variables cont
  _ -> delegateReference m goal cont
  where
    label list = do
      kernel <- constraintKernel m
      variables <- NativeConstraint.labelVariablesMutable kernel list
      nativeLabel m variables cont
    mutableBuiltin name arguments
      | CLP.globalConstraintArity name == Just (length arguments) = True
    mutableBuiltin name [_, _] = name `elem` ["neq", "int_eq", "fd_ne", "fd_le", "fd_lt", "fd_ge", "fd_gt", "in", "reify"]
    mutableBuiltin _ _ = False

-- Immutable compatibility is confined to the leaf boundary. Importing its
-- selected result is trailed, so older Core choices can still restore it.
delegateReference :: Machine -> Term -> Cont -> IO Step
delegateReference m goal cont = do
  let s = mStore m
  -- Without active constraints the goal's exported arguments say all there
  -- is: run it from an empty store, so the cost of a builtin does not grow
  -- with the bindings earlier builtins returned ('leafItems').
  plain <- noConstraints m
  store <- if plain then pure CLP.emptyStore else constraintSnapshot m
  fresh <- freshId s
  dynamicTerms <- case goal of
    Compound "clause" _ -> do
      dynamic <- readIORef (mDynamic m)
      Map.traverseWithKey (\key -> mapM (dynFactToTerm m key) . toList) dynamic
    _ -> pure Map.empty
  let state = (initialState fresh) {ssStore = store, ssDynamic = dynamicTerms}
      items = Reference.solveGoal (mEnv m) maxResolutionDepth state goal
  when traceOn $ do
    cells' <- readIORef (mVarCells m)
    traceMsg ("delegate " ++ show goal ++ " fresh=" ++ show fresh ++ " cells=" ++ show [(v, a) | v <- S.termVarIds goal, Just a <- [IM.lookup v cells']])
  leafItems m items (CLP.stSubst store) cont

nativeLabel :: Machine -> [S.VarId] -> Cont -> IO Step
nativeLabel m variables cont = do
  kernel <- constraintKernel m
  selected <- NativeConstraint.selectLabelMutable False kernel variables
  case selected of
    Left err -> raiseError m err
    Right NativeConstraint.LabelDone -> run m cont
    Right (NativeConstraint.LabelNext pending variable values) ->
      nativeLabelValues m pending variable values cont

nativeLabelValues :: Machine -> [S.VarId] -> S.VarId -> [Integer] -> Cont -> IO Step
nativeLabelValues m _ _ [] _ = backtrack m
nativeLabelValues m variables variable (value : rest) cont = do
  unless (null rest) $ () <$ pushChoice m (AltLabel variables variable rest cont)
  kernel <- constraintKernel m
  before <- Mutable.mark kernel
  result <- Mutable.storeBind kernel variable value
  -- The binding and its propagation can bind attributed variables (and
  -- narrow those with a domain_hook), so their hooks run before the next
  -- variable is chosen.
  acceptMutableWithHooks m kernel before result [] (CLabel variables cont)

nativeMinimum :: Machine -> Term -> [S.VarId] -> Cont -> IO Step
nativeMinimum m cost variables cont = do
  let s = mStore m
  entryHeap <- heapTop s
  entryTrail <- trailTop s
  ref <- newIORef (Minimum entryHeap entryTrail Nothing)
  issues <- newIORef []
  _ <- pushChoice m (AltMinimize ref issues cont)
  pushScope m (SBuffer issues)
  nativeMinimumNode m cost variables ref cont

minimumBound :: IORef Minimum -> IO (Maybe Integer)
minimumBound ref = do
  minimum' <- readIORef ref
  pure (case mnBest minimum' of
    Nothing -> Nothing
    Just (value, _, _, _, _, _, _) -> Just value)

nativeMinimumNode :: Machine -> Term -> [S.VarId] -> IORef Minimum -> Cont -> IO Step
nativeMinimumNode m cost variables ref cont = do
  kernel <- constraintKernel m
  incumbent <- minimumBound ref
  before <- Mutable.mark kernel
  result <- NativeConstraint.boundMinimumMutable kernel cost incumbent
  acceptMutableWithHooks m kernel before result [] (CMinNode True cost variables ref cont)

-- | Pick the next variable of a minimize node, or record a solution.
nativeMinimumSelect :: Machine -> Term -> [S.VarId] -> IORef Minimum -> Cont -> IO Step
nativeMinimumSelect m cost variables ref cont = do
    kernel <- constraintKernel m
    selected <- NativeConstraint.selectLabelMutable True kernel variables
    case selected of
      Left err -> raiseError m err
      Right NativeConstraint.LabelDone -> do
        checked <- NativeConstraint.minimumCostMutable kernel cost
        case checked of
          Left err -> raiseError m err
          Right value -> do
            word <- numberWord (mStore m) (NVInt value)
            run m (CExitMinimize (PWord word) 0 ref)
      Right (NativeConstraint.LabelNext pending variable _) -> do
        domain <- Mutable.domainOf kernel variable
        case domain of
          Just (CLP.Domain (CLP.Fin lower) _ _) ->
            nativeMinimumValues m pending variable lower cost ref cont
          _ -> raiseError m (UnboundedDomain (Var variable))

nativeMinimumValues :: Machine -> [S.VarId] -> S.VarId -> Integer -> Term -> IORef Minimum -> Cont -> IO Step
nativeMinimumValues m variables variable lower cost ref cont = do
  kernel <- constraintKernel m
  before <- Mutable.mark kernel
  incumbent <- minimumBound ref
  restricted <- Mutable.addDomain kernel (Var variable) (CLP.Fin lower) CLP.PosInf
  bounded <- case restricted of
    Right True -> NativeConstraint.boundMinimumMutable kernel cost incumbent
    other -> pure other
  let restore = Mutable.rollback kernel before
      stop checked = restore >> case checked of
        Left err -> raiseError m err
        _ -> backtrack m
  case bounded of
    Left err -> stop (Left err)
    Right False -> stop (Right False)
    Right True -> do
      value <- Mutable.walk kernel (Var variable)
      domain <- Mutable.domainOf kernel variable
      let values = case value of
            IntLit number -> [number]
            _ -> maybe [] id (domain >>= CLP.domainValues)
      case values of
        [] -> stop (Right False)
        number : _ -> do
          assigned <- Mutable.storeBind kernel variable number
          case assigned of
            -- Errors stop this variable's exploration. A failed value or
            -- completed child permits retry from the original prefix.
            Left err -> stop (Left err)
            Right valid -> do
              _ <- pushChoiceWithStore m (Just before)
                (AltOptimize variables variable (number + 1) cost ref cont)
              if valid
                then acceptMutableWithHooks m kernel before (Right True) [] (CMinNode False cost variables ref cont)
                else restore >> backtrack m

leafItems :: Machine -> [SearchItem] -> IM.IntMap Term -> Cont -> IO Step
leafItems m items previous cont = case items of
  [] -> backtrack m
  (item : rest) -> do
    unless (null rest) $ () <$ pushChoice m (AltLeaf rest previous cont)
    case item of
      Found state -> do
        let s = mStore m
            result = ssStore state
        current <- freshId s
        setFreshId s (max current (ssFresh state))
        plain <- noConstraints m
        -- A result with no domains or constraints, while none are active,
        -- only binds variables: install those bindings and leave the
        -- constraint store alone.
        ok <- if plain && IM.null (CLP.stDomains result) && null (CLP.stConstraints result)
          then installConstraintBindings m (IM.toList (IM.difference (CLP.stSubst result) previous))
          else installStore m previous result
        if ok then run m cont else backtrack m
      BranchError err -> raiseItems m [BranchError err] (backtrack m)
      BranchExhausted -> raiseItems m [BranchExhausted] (backtrack m)
      _ -> backtrack m

-- ─── calls ───────────────────────────────────────────────────────────────────

-- | Does the continuation immediately cut any choice points created by the
-- current call as soon as the call returns?
commitsImmediately :: Cont -> Bool
commitsImmediately cont = case cont of
  CExitIf {} -> True
  CExitNot {} -> True
  CReturn h _ Nothing _ _ | h >= 0 -> True
  CReturn (-1) _ Nothing _ next -> commitsImmediately next
  CGoals [] _ _ _ next -> commitsImmediately next
  CGoals (GTrue : gs) b bar d next -> commitsImmediately (CGoals gs b bar d next)
  CGoals (GCut : _) _ _ _ _ -> True
  CStream stream pc _ _ _ h _ next
    | h >= 0 -> True
    | otherwise ->
        let !code = csCode stream
            !op = unsafeAt code pc
         in op == opCut || (op == opProceed && commitsImmediately next)
  _ -> False

-- | Is the continuation guaranteed not to invoke another native clauseUnit
-- (which would overwrite the store's single native choice stack) before
-- cutting or backtracking into this call's choices?
commitsWithoutCall :: Bool -> Cont -> Bool
commitsWithoutCall !rerunFree = go
  where
    go cont = case cont of
      CDone -> rerunFree
      CExitCount {} -> rerunFree
      CExitFindAll {} -> rerunFree
      CExitMinimize {} -> rerunFree
      CLabel {} -> False
      CMinNode {} -> False
      CExitIf {} -> True
      CExitNot {} -> True
      CReturn h _ Nothing _ _ | h >= 0 -> True
      CReturn (-1) _ Nothing _ next -> go next
      CGoals gs _ _ _ next -> goalsWithoutCall gs && go next
      CStream stream pc _ _ _ h _ next
        | h >= 0 -> True
        | otherwise -> streamWithoutCall (csCode stream) pc next
      _ -> False
    goalsWithoutCall [] = True
    goalsWithoutCall (g : gs) = case g of
      GTrue -> goalsWithoutCall gs
      GFail -> True
      GCut -> True
      GUnify {} -> goalsWithoutCall gs
      GEquiv {} -> goalsWithoutCall gs
      GNeq {} -> False
      GIs {} -> goalsWithoutCall gs
      GCmp {} -> goalsWithoutCall gs
      GCheck {} -> goalsWithoutCall gs
      GNote {} -> goalsWithoutCall gs
      _ -> False
    streamWithoutCall code !pc next = case unsafeAt code pc of
      op | op == opProceed -> go next
         | op == opCut -> True
         | op == opFail -> True
         | op == opCheckBound -> streamWithoutCall code (pc + 1) next
         | op == opDoUnify -> streamWithoutCall code (pc + 1) next
         | op == opArgPrep -> streamWithoutCall code (pc + 2) next
         | op == opPutFirst || op == opPutVar || op == opPutConst -> streamWithoutCall code (pc + 3) next
         | op == opPutStruct -> streamWithoutCall code (pc + 4) next
         | op == opPushFirst || op == opPushVar || op == opPushConst -> streamWithoutCall code (pc + 2) next
         | op == opPushStruct -> streamWithoutCall code (pc + 3) next
         | otherwise -> False

-- | Unwrap a direct 'CExitFindAll' continuation (with no intervening goals or
-- return checks) so a rerun-free native clause unit can drain all solutions
-- into @results@ without pushing/popping WAM choice points on each answer.
unwrapFindAllCont :: Cont -> Maybe (IORef [Copy], Pattern, Int, Int)
unwrapFindAllCont cont = case cont of
  CExitFindAll _ results template base entryHeap _ -> Just (results, template, base, entryHeap)
  CGoals [] _ _ _ next -> unwrapFindAllCont next
  CReturn (-1) (-1) Nothing _ next -> unwrapFindAllCont next
  CStream stream pc _ _ _ (-1) (-1) next
    | unsafeAt (csCode stream) pc == opProceed -> unwrapFindAllCont next
  _ -> Nothing

-- No filters, output checks or cuts may intervene. At the terminal native
-- between leaf an unconstrained fresh result has exactly Hi-Lo+1 answers;
-- counting them does not need to bind or allocate each one. The leaf checks
-- that no CLP state can make the answers observable.
unwrapCountCont :: Cont -> Maybe (IORef Integer)
unwrapCountCont cont = case cont of
  CExitCount results _ -> Just results
  CGoals [] _ _ _ next -> unwrapCountCont next
  CReturn (-1) (-1) Nothing _ next -> unwrapCountCont next
  CStream stream pc _ _ _ (-1) (-1) next
    | unsafeAt (csCode stream) pc == opProceed -> unwrapCountCont next
  _ -> Nothing

drainNativeFindAll :: Machine -> Pred -> JitKernel -> Int -> Int -> Int -> Int -> IORef [Copy] -> Pattern -> Int -> Int -> Bool -> Cont -> IO Step
drainNativeFindAll m predicate kernel !saved !entryH !entryTR !d results template !base !entryHeap !hasMore0 cont0 = do
  let !s = mStore m
      loop !hasMore = do
        hAfterSol <- heapTop s
        word <- buildArg m base False template
        copy <- copyOut m 0 word
        setHeapTop s hAfterSol
        modifyIORef' results (copy :)
        if not hasMore
          then backtrack m
          else do
            outcome <- resumeClauseUnit s entryH entryTR d maxResolutionDepth kernel
            case outcome of
              Just (1, _, more) -> loop more
              Just (0, _, _) -> backtrack m
              Just (3, _, _) -> raiseItems m [BranchExhausted] (backtrack m)
              Nothing -> do
                unwindTrail s entryTR
                when (saved > 0) $ do
                  loadArgs s saved (pArity predicate)
                  setHeapTop s saved
                writeIORef results []
                entry <- choiceTop m
                callClausesInterpreted m 0 predicate entry d cont0
              _ -> backtrack m
  loop hasMore0

-- | Call with the arguments in the registers.
callPredicate :: Machine -> Int -> Int -> Pred -> Maybe Trust -> Cont -> IO Step
callPredicate m frame !depth predicate trust cont0 = case pDecls predicate of
  [] -> callPlain m frame depth predicate cont0
  _ -> callDeclared m frame depth predicate trust cont0
{-# INLINE callPredicate #-}

-- | A call to a predicate without declared contracts: there is no
-- signature to select, no guard to push and no return to check. Only an
-- inferred switch can make it commit after its first solution.
callPlain :: Machine -> Int -> Int -> Pred -> Cont -> IO Step
callPlain m frame !depth predicate cont0 = do
  let s = mStore m
  top <- heapTop s
  limit <- readReg s rGCLIM
  if top > limit
    then collect m cont0 (pArity predicate) >>= enter 0
    else enter frame cont0
  where
    enter frame' cont = do
      if depth > maxResolutionDepth
        then raiseItems m [BranchExhausted] (backtrack m)
        else case (pJit predicate, mSlotStats m) of
          (Just kernel, Nothing) | jitEnabled -> if jkScan kernel >= 0 then scanPlain frame' kernel depth cont else do
            let !s = mStore m
                !immCommit = commitsImmediately cont
                !rf = jitRerunFree kernel
                !findAllTarget = unwrapFindAllCont cont
                !noCallCommit = immCommit || commitsWithoutCall rf cont || isJust findAllTarget
            switchCommit <-
              if noCallCommit
                then pure False
                else case pSwitch predicate of
                  Nothing -> pure False
                  Just positions -> switchGround s positions
            let !allowChoices = noCallCommit || switchCommit
                !needSaved = (noCallCommit && not immCommit && isNothing findAllTarget) || (not rf && isJust findAllTarget)
            saved <- if needSaved then saveArgs s (pArity predicate) else pure 0
            entryH <- heapTop s
            entryTR <- trailTop s
            outcome <- invokeJitKernelWith allowChoices s depth maxResolutionDepth kernel
            case outcome of
              Just (1, _, hasMore) -> case findAllTarget of
                Just (results, template, base, entryHeap) | hasMore ->
                  drainNativeFindAll m predicate kernel saved entryH entryTR depth results template base entryHeap hasMore cont
                _ -> do
                  when (hasMore && needSaved) $ do
                    _ <- pushChoice m (AltNative predicate kernel saved entryH entryTR depth cont)
                    pure ()
                  run m cont
              Just (0, _, _) -> do
                when needSaved (setHeapTop s saved)
                backtrack m
              Just (3, _, _) -> do
                when needSaved (setHeapTop s saved)
                raiseItems m [BranchExhausted] (backtrack m)
              _ -> do
                when needSaved (setHeapTop s saved)
                enterPlainInterpreted frame' cont depth
          _ -> enterPlainInterpreted frame' cont depth
    scanPlain frame' kernel d cont = do
      entry <- choiceTop m
      returnCont <- scanCommit m predicate entry cont
      outcome <- scanRun m predicate kernel d returnCont
      if outcome == scanMatched
        then run m returnCont
        else
          if outcome == scanNoMatch
            then backtrack m
            else callClausesInterpreted m frame' predicate entry d returnCont
    enterPlainInterpreted frame' cont d = case pFact2 predicate of
      Just table -> do
        let !s = mStore m
        a0 <- readArg s 0 >>= deref s
        let !t0 = tagOf a0
        if t0 == tagInt || t0 == tagAtm || t0 == tagChr
          then
            let !w1 = lookupFact2 table a0
             in if w1 == 0
                  then backtrack m
                  else do
                    a1 <- readArg s 1
                    ok <- unify s w1 a1
                    if ok then run m cont else backtrack m
          else enterPlainInterpretedSlow frame' cont d
      Nothing -> enterPlainInterpretedSlow frame' cont d
    enterPlainInterpretedSlow frame' cont d = do
      let !s = mStore m
      entry <- choiceTop m
      cands <- candidateClauses s predicate
      case cands of
        NoCandidate -> backtrack m
        OneCandidate ordinal
          | null (clBody (pClauses predicate ! ordinal)) ->
              tryClauseWithFrame m frame' predicate ordinal entry d cont
        _ -> do
          -- A continuation that already commits at an older height covers
          -- this call's choice points as well: the call keeps it whether or
          -- not it would commit, so the groundness test is skipped.
          returnCont <- case cont of
            CReturn h _ Nothing _ _ | h >= 0 -> pure cont
            CStream _ _ _ _ _ h _ _ | h >= 0 -> pure cont
            _ -> do
              commits <- case pSwitch predicate of
                Nothing -> pure False
                Just positions -> switchGround s positions
              if not commits
                then pure cont
                else do
                  guardBase <- guardTop m
                  pure $ case cont of
                    CStream s' pc' base' bar' d' (-1) (-1) next' ->
                      CStream s' pc' base' bar' d' entry guardBase next'
                    _ -> CReturn entry guardBase Nothing (contDepth cont) cont
          dispatchCandidates m frame' predicate entry d returnCont cands

-- | A call to a predicate with declared contracts.
callDeclared :: Machine -> Int -> Int -> Pred -> Maybe Trust -> Cont -> IO Step
callDeclared m frame !depth predicate trust cont0 = do
  let s = mStore m
      key = pKey predicate
      n = pArity predicate
  top <- heapTop s
  limit <- readReg s rGCLIM
  cont <- if top > limit then collect m cont0 n else pure cont0
  selected <- selectSignatureWith m predicate trust
  case selected of
    Left err -> raiseError m err
    Right signature -> do
      commits <- commitsAfterSuccess m predicate signature
      let required = case signature of
            Just sig | P.sigDet sig == S.Det -> Just S.Det
            Just sig | P.sigDet sig == S.Multi -> Just S.Multi
            _ -> Nothing
      -- A signature of unconstrained arguments (any sort, no output mode)
      -- has nothing to check on return.
      checked <- case signature of
        Just sig | not (pTrustReturn predicate), any needsReturnCheck (P.sigArgs sig) -> do
          args <- mapM (readArg s) [0 .. n - 1]
          pure (Just (key, sig, args))
        _ -> pure Nothing
      if depth > maxResolutionDepth
        then raiseItems m [BranchExhausted] (backtrack m)
        else do
          entry <- choiceTop m
          guardBase <- guardTop m
          forM_ required (pushGuard m key)
          let hasGuard = required /= Nothing
              -- A committing return marks and removes every guard pushed
              -- since its base, so a call needing only a commit or a guard
              -- and no check can share such a frame.
              returnCont = case (commits || hasGuard, checked, cont) of
                (False, Nothing, _) -> cont
                (True, Nothing, CReturn h _ Nothing _ _) | h >= 0 -> cont
                (True, Nothing, CStream _ _ _ _ _ h _ _) | h >= 0 -> cont
                (True, Nothing, CStream s' pc' base' bar' d' (-1) (-1) next') ->
                  CStream s' pc' base' bar' d' (if commits then entry else -1) (if commits || hasGuard then guardBase else -1) next'
                _ -> CReturn (if commits then entry else -1) (if commits || hasGuard then guardBase else -1) checked (contDepth cont) cont
          barrier <- choiceTop m
          callClausesWithFrame m (if top > limit then 0 else frame) predicate barrier depth returnCont

needsReturnCheck :: S.ArgSpec -> Bool
needsReturnCheck spec = S.argSort spec /= S.SAny || S.argMode spec == S.ModeOut

-- A local operand can be overwritten only after all its outgoing arguments
-- have been materialised. Choices protect older frames through their heap
-- mark; suspended plans protect the frame explicitly. Collection detaches
-- plans into PWord operands and invalidates the offered frame.
tailFrame :: Store -> Int -> Cont -> IO Int
tailFrame s base cont
  | base <= 0 || not (frameDead base cont) = pure 0
  | otherwise = do
      oldest <- hb s
      if base - 1 < oldest then pure 0 else do
        marker <- readCell s (base - 1)
        pure $ if tagOf marker == tagFun then markerVars marker else 0

-- | Whether no pending continuation can resume the activation at @base@,
-- so its slots are dead once the current goal list ends. The last goal of a
-- goal list is not enough: an if-then-else branch, a disjunct or a cut
-- continues in the same activation through its continuation.
frameDead :: Int -> Cont -> Bool
frameDead base = dead
  where
    dead CDone = True
    -- Activations are allocated above their callers; in-place tail reuse
    -- preserves that order. A nonempty older caller therefore also proves
    -- that all its ancestors predate this frame. Detached plans use base 0.
    dead (CGoals gs other _ _ next)
      | null gs = dead next
      | other == base = False
      | other < base = True
      | otherwise = dead next
    dead (CStream _ _ other _ _ _ _ next) = if other == base then False else other < base || dead next
    dead (CReturn _ _ _ _ next) = dead next
    dead (CExitIf _ _ other _ _ next) = other /= base && dead next
    dead (CExitNot _ _ _) = True
    dead (CExitCount {}) = True
    dead (CExitFindAll _ _ _ other _ _) = other /= base
    dead (CExitTable _) = False
    dead (CLabel _ next) = dead next
    dead (CMinNode _ _ _ _ next) = dead next
    dead (CExitMinimize _ other _) = other /= base

-- ─── the clause stream ───────────────────────────────────────────────────────

-- | Whether clauses that have a stream run on it. The flag exists so that a
-- divergence can be bisected between the two interpreters, and so that the
-- tree path stays exercisable after the fragment grows.
streamEnabled :: Bool
streamEnabled = unsafePerformIO (maybe True (/= "0") <$> lookupEnv "INFERA_CORE_STREAM")
{-# NOINLINE streamEnabled #-}

-- | A head match that failed. A sentinel rather than 'Maybe': the head
-- matcher runs once per clause activation and every box counts.
streamFailed :: Int
streamFailed = -1

-- | Run a clause's instruction stream. A stream is the clause's head match,
-- which is the leading run of @GET_*@ instructions, followed by its body; the
-- activation is already allocated and initialized by the caller, so the stream
-- only has to leave the same store, trail and control state that 'matchHead'
-- and 'step'' would.
--
-- Every function here is top-level and takes the frame it works on as
-- arguments. A local recursive loop that captured the frame would allocate a
-- closure group per clause activation, which costs more than the dispatch it
-- saves.
runStream :: Machine -> ClauseStream -> Int -> Int -> Int -> Int -> Cont -> IO Step
runStream m stream !pc !base !barrier !depth !next = streamCode m stream pc 0 base barrier depth next

-- | One instruction. @sp@ is the operand stack: the argument registers at and
-- above the callee's arity, which a call does not otherwise use, as in WAM.
streamCode :: Machine -> ClauseStream -> Int -> Int -> Int -> Int -> Int -> Cont -> IO Step
streamCode m !stream !pc !sp !base !barrier !depth !next = case () of
  _ | op == opProceed -> run m next
    | op == opCheckBound -> do
        pending <- readReg s rBOUND
        if pending > 0
          then reconciled m (CStream stream (pc + 1) base barrier depth (-1) (-1) next)
          else streamCode m stream (pc + 1) sp base barrier depth next
    | op == opCut -> cutTo m barrier >> streamCode m stream (pc + 1) sp base barrier depth next
    | op == opFail -> backtrack m
    | op == opCall -> do
        let !entry = unsafeAt code (pc + 1)
            !arity = unsafeAt code (pc + 2)
        predicate <- streamCallTarget stream entry
        pending <- arithData s
        when (pending > 0) (normalizeArgs m (pEvalArgs predicate))
        callPredicate m 0 (depth + 1) predicate (streamCallTrust stream entry)
          (CStream stream (pc + 3) base barrier depth (-1) (-1) next)
    | op == opExecute -> do
        let !entry = unsafeAt code (pc + 1)
            !arity = unsafeAt code (pc + 2)
        predicate <- streamCallTarget stream entry
        pending <- arithData s
        when (pending > 0) (normalizeArgs m (pEvalArgs predicate))
        callPredicate m base depth predicate (streamCallTrust stream entry) next
    | op == opEscape ->
        runGoals m (streamEscapeGoals stream (unsafeAt code (pc + 1))) base barrier depth next
    | op == opArgPrep -> streamCode m stream (pc + 2) (unsafeAt code (pc + 1)) base barrier depth next
    | op == opPutFirst -> do
        let !i = unsafeAt code (pc + 1)
            !off = unsafeAt code (pc + 2)
            !addr = base + off
        -- A first occurrence is still unbound and unreferenced: the value is
        -- installed without a binding transaction. A constructor for an
        -- unbound argument introduces its variable here, as buildArg does.
        writeCell s addr (refWord addr)
        word <- slotWord s base off
        writeArg s i word
        streamCode m stream (pc + 3) sp base barrier depth next
    | op == opPutVar -> do
        let !i = unsafeAt code (pc + 1)
            !off = unsafeAt code (pc + 2)
            !addr = base + off
        word <- readCell s addr
        value <- if word == refWord addr then operandAt s base off else pure word
        writeArg s i value
        streamCode m stream (pc + 3) sp base barrier depth next
    | op == opPutConst -> do
        writeArg s (unsafeAt code (pc + 1)) (unsafeAt code (pc + 2))
        streamCode m stream (pc + 3) sp base barrier depth next
    | op == opPutStruct -> do
        let !i = unsafeAt code (pc + 1)
            !f = unsafeAt code (pc + 2)
            !n = unsafeAt code (pc + 3)
        word <- streamStructure s f sp n
        writeArg s i word
        streamCode m stream (pc + 4) (sp - n) base barrier depth next
    | op == opPushFirst -> do
        let !off = unsafeAt code (pc + 1)
            !addr = base + off
        writeCell s addr (refWord addr)
        word <- slotWord s base off
        writeArg s sp word
        streamCode m stream (pc + 2) (sp + 1) base barrier depth next
    | op == opPushVar -> do
        let !off = unsafeAt code (pc + 1)
            !addr = base + off
        word <- readCell s addr
        value <- if word == refWord addr then operandAt s base off else pure word
        writeArg s sp value
        streamCode m stream (pc + 2) (sp + 1) base barrier depth next
    | op == opPushConst -> do
        writeArg s sp (unsafeAt code (pc + 1))
        streamCode m stream (pc + 2) (sp + 1) base barrier depth next
    | op == opPushStruct -> do
        let !f = unsafeAt code (pc + 1)
            !n = unsafeAt code (pc + 2)
        word <- streamStructure s f sp n
        writeArg s (sp - n) word
        streamCode m stream (pc + 3) (sp - n + 1) base barrier depth next
    | op == opDoUnify -> do
        a <- readArg s 0
        b <- readArg s 1
        ok <- unify s a b
        if ok
          then streamCode m stream (pc + 1) sp base barrier depth next
          else backtrack m
    | op >= opGetFirst && op <= opGetListFirst -> do
        after <- streamHead m stream base pc
        if after == streamFailed
          then backtrack m
          else streamCode m stream after sp base barrier depth next
    | otherwise -> pure (Abandon ("core: unknown stream opcode " ++ show op))
  where
    !s = mStore m
    !code = csCode stream
    !op = unsafeAt code pc

-- | The pair of children a two-argument constructor pops, or the general
-- list for any other arity.
streamStructure :: Store -> Word' -> Int -> Int -> IO Word'
streamStructure s functor sp n = case n of
  2 -> do
    a <- readArg s (sp - 2)
    b <- readArg s (sp - 1)
    structure2 s functor a b
  _ -> do
    addr <- reserveCells s (n + 1)
    ground <- copyPushed s (sp - n) (addr + 1) n True
    writeCell s addr (if ground then functor .|. groundBit else functor)
    pure (strWord addr)
{-# INLINE streamStructure #-}

-- | Move @n@ pushed values from the operand stack into argument cells,
-- returning whether all of them are ground.
copyPushed :: Store -> Int -> Int -> Int -> Bool -> IO Bool
copyPushed s !from !to !n !ground
  | n <= 0 = pure ground
  | otherwise = do
      w <- readArg s from
      writeCell s to w
      g <- if ground then groundNowWord s w else pure False
      copyPushed s (from + 1) (to + 1) (n - 1) g

-- | Match every consecutive head-argument instruction, returning the offset of
-- the first instruction after them or 'streamFailed'.
streamHead :: Machine -> ClauseStream -> Int -> Int -> IO Int
streamHead m !stream !base !pc = do
  p <- cellsPtr (mStore m)
  streamHeadPtr m p stream base pc
{-# INLINE streamHead #-}

streamHeadPtr :: Machine -> Ptr Int -> ClauseStream -> Int -> Int -> IO Int
streamHeadPtr m !p !stream !base !pc = case () of
  _ | op == opGetFirst -> do
        arg <- readArg s (unsafeAt code (pc + 1))
        d <- derefPtr p arg
        pokeAt p (base + unsafeAt code (pc + 2)) d
        streamHeadPtr m p stream base (pc + 3)
    | op == opGetVar -> do
        arg <- readArg s (unsafeAt code (pc + 1))
        word <- slotWord s base (unsafeAt code (pc + 2))
        p' <- cellsPtr s
        ok <- unifyPtr s p' word arg
        if ok then streamHeadPtr m p' stream base (pc + 3) else pure streamFailed
    | op == opGetConst -> do
        arg <- readArg s (unsafeAt code (pc + 1))
        ok <- unifyPtr s p (unsafeAt code (pc + 2)) arg
        if ok then streamHeadPtr m p stream base (pc + 3) else pure streamFailed
    | op == opGetListFirst -> do
        let !functor = unsafeAt code (pc + 3)
            !h = unsafeAt code (pc + 4)
            !t = unsafeAt code (pc + 5)
        arg <- readArg s (unsafeAt code (pc + 1))
        d <- derefPtr p arg
        case tagOf d of
          tag | tag == tagStr -> do
            f <- peekAt p (valOf d)
            if funKey f /= functor
              then pure streamFailed
              else do
                headWord <- peekAt p (valOf d + 1) >>= derefPtr p
                tailWord <- peekAt p (valOf d + 2) >>= derefPtr p
                pokeAt p (base + h) headWord
                pokeAt p (base + t) tailWord
                streamHeadPtr m p stream base (pc + 6)
            | tag == tagRef -> do
                -- Two fresh variables: the cons holds nothing the target can
                -- occur in.
                built <- writeListFirst s base functor h t
                bind s (valOf d) built
                p' <- cellsPtr s
                streamHeadPtr m p' stream base (pc + 6)
            | otherwise -> pure streamFailed
    | op == opGetStruct -> do
        let !entry = unsafeAt code (pc + 2)
            !functor = unsafeAt code (pc + 3)
            !n = unsafeAt code (pc + 4)
            !after = unsafeAt code (pc + 5)
        arg <- readArg s (unsafeAt code (pc + 1))
        d <- derefPtr p arg
        case tagOf d of
          tag | tag == tagStr -> do
            f <- peekAt p (valOf d)
            if funKey f /= functor
              then pure streamFailed
              else do
                rest <- streamOperandsPtr m p stream base (valOf d + 1) n (pc + 6)
                if rest == streamFailed
                  then pure streamFailed
                  else do
                    p' <- cellsPtr s
                    streamHeadPtr m p' stream base rest
            | tag == tagRef -> do
                -- Write mode: the same operand instructions build the
                -- structure, then only its repeated variables are
                -- occurs-checked before the binding.
                ok <- writeAndBind m stream base entry functor n (pc + 6) (valOf d)
                if ok
                  then do
                    p' <- cellsPtr s
                    streamHeadPtr m p' stream base after
                  else pure streamFailed
            | otherwise -> pure streamFailed
    | otherwise -> pure pc
  where
    !s = mStore m
    !code = csCode stream
    !op = unsafeAt code pc

-- | The @n@ unify operands for the argument cells from @cell@ upwards.
streamOperandsPtr :: Machine -> Ptr Int -> ClauseStream -> Int -> Int -> Int -> Int -> IO Int
streamOperandsPtr m !p !stream !base !cell !n !pc
  | n <= 0 = pure pc
  | op == opUF = do
      w <- peekAt p cell >>= derefPtr p
      pokeAt p (base + unsafeAt code (pc + 1)) w
      streamOperandsPtr m p stream base (cell + 1) (n - 1) (pc + 2)
  | op == opUV = do
      word <- peekAt p cell
      value <- slotWord s base (unsafeAt code (pc + 1))
      p' <- cellsPtr s
      ok <- unifyPtr s p' value word
      if ok then streamOperandsPtr m p' stream base (cell + 1) (n - 1) (pc + 2) else pure streamFailed
  | op == opUC = do
      word <- peekAt p cell
      ok <- unifyPtr s p (unsafeAt code (pc + 1)) word
      if ok then streamOperandsPtr m p stream base (cell + 1) (n - 1) (pc + 2) else pure streamFailed
  | op == opUSF = do
      let !functor = unsafeAt code (pc + 2)
          !h = unsafeAt code (pc + 3)
          !t = unsafeAt code (pc + 4)
          !after = unsafeAt code (pc + 5)
      word <- peekAt p cell
      d <- derefPtr p word
      case tagOf d of
        tag | tag == tagStr -> do
          f <- peekAt p (valOf d)
          if funKey f /= functor
            then pure streamFailed
            else do
              headWord <- peekAt p (valOf d + 1) >>= derefPtr p
              tailWord <- peekAt p (valOf d + 2) >>= derefPtr p
              pokeAt p (base + h) headWord
              pokeAt p (base + t) tailWord
              streamOperandsPtr m p stream base (cell + 1) (n - 1) (pc + 6)
          | tag == tagRef -> do
              built <- writeListFirst s base functor h t
              bind s (valOf d) built
              p' <- cellsPtr s
              streamOperandsPtr m p' stream base (cell + 1) (n - 1) after
          | otherwise -> pure streamFailed
  | op == opUS = do
      let !entry = unsafeAt code (pc + 1)
          !functor = unsafeAt code (pc + 2)
          !k = unsafeAt code (pc + 3)
          !after = unsafeAt code (pc + 4)
      word <- peekAt p cell
      d <- derefPtr p word
      case tagOf d of
        tag | tag == tagStr -> do
          f <- peekAt p (valOf d)
          if funKey f /= functor
            then pure streamFailed
            else do
              next <- streamOperandsPtr m p stream base (valOf d + 1) k (pc + 5)
              if next == streamFailed
                then pure streamFailed
                else do
                  p' <- cellsPtr s
                  streamOperandsPtr m p' stream base (cell + 1) (n - 1) next
          | tag == tagRef -> do
              ok <- writeAndBind m stream base entry functor k (pc + 5) (valOf d)
              if ok
                then do
                  p' <- cellsPtr s
                  streamOperandsPtr m p' stream base (cell + 1) (n - 1) after
                else pure streamFailed
          | otherwise -> pure streamFailed
  | otherwise = pure streamFailed
  where
    !s = mStore m
    !code = csCode stream
    !op = unsafeAt code pc

-- ─── write mode ──────────────────────────────────────────────────────────────

-- | A head structure met by an unbound cell, built from the operand
-- instructions read mode would have matched (WAM write mode), then bound to
-- that cell. Only the structure's repeated variables, listed in its side
-- entry, can already hold the cell, so only they are occurs-checked; a
-- structure of fresh variables and constants binds unconditionally.
writeAndBind :: Machine -> ClauseStream -> Int -> Int -> Word' -> Int -> Int -> Int -> IO Bool
writeAndBind m !stream !base !entry !functor !n !pc !target = do
  let !s = mStore m
  addr <- reserveCells s (n + 1)
  packed <- writeOperands m stream base (addr + 1) n pc True
  writeCell s addr (if odd packed then functor .|. groundBit else functor)
  cyclic <- case unsafeAt (csRefs stream) entry of
    SRefOccurs slots -> occursInSlots s base target slots
    _ -> pure True
  if cyclic
    then pure False
    else bind s target (strWord addr) >> pure True

-- | Does the cell occur in any of these activation slots' values?
occursInSlots :: Store -> Int -> Int -> [Int] -> IO Bool
occursInSlots _ _ _ [] = pure False
occursInSlots s !base !target (off : rest) = do
  hit <- occursIn s target (refWord (base + off))
  if hit then pure True else occursInSlots s base target rest

-- | Fill @n@ argument cells from @cell@ upwards by running the unify
-- operands at @pc@ in write mode. The result packs the offset after the
-- operands with the cells' groundness: @2 * pc + 1@ when all are ground.
--
-- A fresh variable, or a repeated one still unbound in its slot, becomes
-- the argument cell itself, and the slot refers to it, as 'fillArguments'
-- does for the tree interpreter's constructors. A nested structure is
-- reserved above its parent and built the same way.
writeOperands :: Machine -> ClauseStream -> Int -> Int -> Int -> Int -> Bool -> IO Int
writeOperands m !stream !base !cell !n !pc !ground
  | n <= 0 = pure (2 * pc + (if ground then 1 else 0))
  | op == opUF = do
      let !slot = base + unsafeAt code (pc + 1)
      writeCell s cell (refWord cell)
      writeCell s slot (refWord cell)
      writeOperands m stream base (cell + 1) (n - 1) (pc + 2) False
  | op == opUV = do
      let !slot = base + unsafeAt code (pc + 1)
      value <- readCell s slot
      if value == refWord slot
        then do
          -- An unbound local escapes into this argument: an ordinary,
          -- trailed binding redirects the slot to it.
          writeCell s cell (refWord cell)
          bind s slot (refWord cell)
          writeOperands m stream base (cell + 1) (n - 1) (pc + 2) False
        else do
          writeCell s cell value
          g <- if ground then groundNowWord s value else pure False
          writeOperands m stream base (cell + 1) (n - 1) (pc + 2) g
  | op == opUC = do
      let !w = unsafeAt code (pc + 1)
      writeCell s cell w
      g <- if ground then groundNowWord s w else pure False
      writeOperands m stream base (cell + 1) (n - 1) (pc + 2) g
  | op == opUSF = do
      built <- writeListFirst s base (unsafeAt code (pc + 2)) (unsafeAt code (pc + 3)) (unsafeAt code (pc + 4))
      writeCell s cell built
      writeOperands m stream base (cell + 1) (n - 1) (unsafeAt code (pc + 5)) False
  | op == opUS = do
      let !functor = unsafeAt code (pc + 2)
          !k = unsafeAt code (pc + 3)
      addr <- reserveCells s (k + 1)
      packed <- writeOperands m stream base (addr + 1) k (pc + 5) True
      let !childGround = odd packed
      writeCell s addr (if childGround then functor .|. groundBit else functor)
      writeCell s cell (strWord addr)
      writeOperands m stream base (cell + 1) (n - 1) (unsafeAt code (pc + 4)) (ground && childGround)
  | otherwise = pure (2 * pc + (if ground then 1 else 0))
  where
    !s = mStore m
    !code = csCode stream
    !op = unsafeAt code pc

-- | A two-argument constructor of two fresh variables (the head @[H | T]@
-- met by an unbound cell): both live in its own cells, and the slots refer
-- to them. It is never ground.
writeListFirst :: Store -> Int -> Word' -> Int -> Int -> IO Word'
writeListFirst s !base !functor !h !t = do
  addr <- reserveCells s 3
  writeCell s addr functor
  writeCell s (addr + 1) (refWord (addr + 1))
  writeCell s (addr + 2) (refWord (addr + 2))
  writeCell s (base + h) (refWord (addr + 1))
  writeCell s (base + t) (refWord (addr + 2))
  pure (strWord addr)

streamCallTarget :: ClauseStream -> Int -> IO Pred
streamCallTarget stream entry = case unsafeAt (csRefs stream) entry of
  SRefCall ref _ -> readIORef ref
  _ -> error "core: stream call entry is not a call"

streamCallTrust :: ClauseStream -> Int -> Maybe Trust
streamCallTrust stream entry = case unsafeAt (csRefs stream) entry of
  SRefCall _ trust -> trust
  _ -> error "core: stream call entry is not a call"

streamEscapeGoals :: ClauseStream -> Int -> [Goal]
streamEscapeGoals stream entry = case unsafeAt (csRefs stream) entry of
  SRefEscape goals -> goals
  _ -> error "core: stream escape entry is not an escape"


-- | Select and try the clauses of a predicate against the registers.
callClauses :: Machine -> Pred -> Int -> Int -> Cont -> IO Step
callClauses m = callClausesWithFrame m 0


-- | Horizon 5B: Canonical 64-bit packed tuple key for 1- and 2-argument
-- immediate/single-output tabled subgoals, avoiding full heap Term AST traversal
-- when arguments are immediate integers/atoms or a single output REF.
packTableKeyImmediate :: Store -> Int -> IO (Maybe Word')
packTableKeyImmediate s !arity
  | arity == 1 = do
      w0 <- readArg s 0 >>= deref s
      let !t0 = tagOf w0
      if t0 == tagInt || t0 == tagAtm
        then pure (Just w0)
        else if t0 == tagRef
          then pure (Just 0x55550000)
          else pure Nothing
  | arity == 2 = do
      w0 <- readArg s 0 >>= deref s
      w1 <- readArg s 1 >>= deref s
      let !t0 = tagOf w0
          !t1 = tagOf w1
          ok0 = t0 == tagInt || t0 == tagAtm || t0 == tagRef
          ok1 = t1 == tagInt || t1 == tagAtm || t1 == tagRef
      if not (ok0 && ok1) || (t0 == tagRef && t1 == tagRef && w0 == w1)
        then pure Nothing
        else do
          let !k0 = if t0 == tagRef then 0x55550000 else w0
              !k1 = if t1 == tagRef then 0x55550001 else w1
          pure (Just (k0 * 0x1E3779B97F4A7C15 + k1))
  | otherwise = pure Nothing
{-# INLINE packTableKeyImmediate #-}

-- | Horizon 3A: Inline unit base-case short-circuiting for binary/tree-recursive
-- predicates (such as `fib/2` or `tree_sum/2`) when called with `[PSlot inSlot, PFirst outSlot]`.
tryUnitBaseCall :: Store -> Int -> Pred -> Int -> Int -> IO Bool
tryUnitBaseCall s !base predicate !inSlot !outSlot = do
  w0 <- readCell s (base + inSlot) >>= deref s
  let !t0 = tagOf w0
  if t0 /= tagInt && t0 /= tagAtm
    then pure False
    else do
      let !clauses = pClauses predicate
          !nClauses = numElements clauses
          !v0 = valOf w0
          scan !i !found
            | i >= nClauses = found
            | otherwise =
                let cl = clauses ! i
                 in case (clHead cl, clBody cl) of
                      ([PWord pw, PWord outW], [])
                        | pw == w0 ->
                            case found of
                              Nothing -> scan (i + 1) (Just outW)
                              Just _ -> Nothing
                        | otherwise -> scan (i + 1) found
                      (PFirst s0 : _, GCmp op _ _ (PlanSlot s') (PlanImm rhs) : _)
                        | t0 == tagInt && s0 == s' && not (cmpAccepts op (compare v0 rhs)) ->
                            scan (i + 1) found
                      (PFirst s0 : _, GCmp op _ _ (PlanImm lhs) (PlanSlot s') : _)
                        | t0 == tagInt && s0 == s' && not (cmpAccepts op (compare lhs v0)) ->
                            scan (i + 1) found
                      (PStruct _ _ : _, _) ->
                        scan (i + 1) found
                      _ -> Nothing
      case scan 0 Nothing of
        Just outW -> do
          writeCell s (base + outSlot) outW
          pure True
        Nothing -> pure False
{-# INLINE tryUnitBaseCall #-}

-- | Horizon 3B: Fused non-tail recursive frame reclamation on final `GIs` goal.
-- Callers must first prove the frame dead with 'frameDead'.
tryReclaimFrame :: Store -> Int -> IO ()
tryReclaimFrame s !base = do
  h <- heapTop s
  hLim <- hb s
  clp <- readReg s rCLP
  when (clp == 0 && hLim <= base && h > base && h - base <= 16) $ do
    let checkLoop !a
          | a >= h = setHeapTop s base
          | otherwise = do
              w <- readCell s a
              let !t = tagOf w
              when (t == tagInt || t == tagAtm || (t == tagRef && valOf w < base)) $
                checkLoop (a + 1)
    checkLoop base
{-# INLINE tryReclaimFrame #-}


callClausesWithFrame :: Machine -> Int -> Pred -> Int -> Int -> Cont -> IO Step
callClausesWithFrame m frame predicate barrier depth returnCont =
  case (pJit predicate, mSlotStats m) of
    (Just kernel, Nothing) | jitEnabled -> if jkScan kernel >= 0 then scanClauses kernel else do
      outcome <- invokeJitKernel (mStore m) depth maxResolutionDepth kernel
      case outcome of
        Just (1, _) -> run m returnCont
        Just (0, _) -> backtrack m
        Just (3, _) -> raiseItems m [BranchExhausted] (backtrack m)
        _ -> callClausesInterpreted m frame predicate barrier depth returnCont
    _ -> callClausesInterpreted m frame predicate barrier depth returnCont
  where
    scanClauses kernel = do
      outcome <- scanRun m predicate kernel depth returnCont
      if outcome == scanMatched
        then run m returnCont
        else
          if outcome == scanNoMatch
            then backtrack m
            else callClausesInterpreted m frame predicate barrier depth returnCont

-- | The continuation of a list search called from 'callPlain': the commit
-- an inferred switch asks for, as for interpreted candidates.
scanCommit :: Machine -> Pred -> Int -> Cont -> IO Cont
scanCommit m predicate entry cont = case cont of
  CReturn h _ Nothing _ _ | h >= 0 -> pure cont
  CStream _ _ _ _ _ h _ _ | h >= 0 -> pure cont
  _ -> do
    commits <- case pSwitch predicate of
      Nothing -> pure False
      Just positions -> switchGround (mStore m) positions
    if not commits
      then pure cont
      else do
        guardBase <- guardTop m
        pure $ case cont of
          CStream s' pc' base' bar' d' (-1) (-1) next' ->
            CStream s' pc' base' bar' d' entry guardBase next'
          _ -> CReturn entry guardBase Nothing (contDepth cont) cont
{-# NOINLINE scanCommit #-}

-- | Run a list search's native kernel ('scanShape') on the argument
-- registers. A match at a cons with more list after it pushes a choice point
-- that retries the step clause (the predicate's second) on that cons, with
-- the marks from before the kernel ran, so backtracking undoes the match and
-- continues the search exactly as the interpreter would. The saved
-- arguments sit below the choice's heap mark. After a bailout the list
-- argument's register holds the position the kernel reached, and the caller
-- runs the clauses from there. (Not part of the interpreter's recursive
-- group, so adding it changes nothing GHC inlines there.)
scanRun :: Machine -> Pred -> JitKernel -> Int -> Cont -> IO Int
scanRun m predicate kernel depth returnCont = do
  let !s = mStore m
      !pos = jkScan kernel
  tr0 <- trailTop s
  (code, w) <- invokeScanKernel s kernel
  if code == jitSuccess
    then do
      rest <- readCell s (valOf w + 2) >>= deref s
      let !t = tagOf rest
      when (t == tagRef || t == tagStr) $ do
        writeArg s pos w
        saved <- saveArgs s (pArity predicate)
        h0 <- heapTop s
        () <$ pushChoiceMarked m h0 tr0 1 (AltClauses predicate scanOrdinals saved depth returnCont)
      pure scanMatched
    else
      if code == jitFailure
        then pure scanNoMatch
        else do
          when (code == jitBailout) (writeArg s pos w)
          pure scanInterpret
{-# NOINLINE scanRun #-}

scanMatched, scanNoMatch, scanInterpret :: Int
scanMatched = 1
scanNoMatch = 0
scanInterpret = 2

-- | A list search's two clauses, as the candidates its choice points retry.
scanOrdinals :: UArray Int Int
scanOrdinals = IA.listArray (0, 1) [0, 1]
{-# NOINLINE scanOrdinals #-}

callClausesInterpreted :: Machine -> Int -> Pred -> Int -> Int -> Cont -> IO Step
callClausesInterpreted m frame predicate barrier depth returnCont = do
  let !s = mStore m
  cands <- candidateClauses s predicate
  dispatchCandidates m frame predicate barrier depth returnCont cands

dispatchCandidates m frame predicate barrier depth returnCont candidates = do
  let !s = mStore m
  case candidates of
    NoCandidate -> backtrack m
    OneCandidate ordinal -> tryClauseWithFrame m frame predicate ordinal barrier depth returnCont
    Candidates ordinals -> do
      clp <- readReg s rCLP
      if clp == 0
        then do
          -- Reserve the saved-argument slots below h0 without copying argRegs;
          -- writeSavedArgs copies them only if a non-final candidate succeeds.
          saved <- reserveCells s (pArity predicate)
          h0 <- heapTop s
          tr0 <- trailTop s
          older <- hb s
          setHb s h0
          shallowCandidates m frame predicate ordinals saved h0 tr0 older 0 barrier depth returnCont
        else do
          saved <- saveArgs s (pArity predicate)
          let !alt = AltClauses predicate ordinals saved depth returnCont
          choice <- pushChoice m alt
          let !barrier' = min barrier choice
          tryClause m predicate (ordinals `unsafeAt` 0) barrier' depth returnCont

-- | Shallow backtracking over a call's candidates, as in WAM: try each
-- head with the choice boundary raised to the entry heap top, so that every
-- binding it makes is trailed, but push no choice point yet. A head that
-- fails is undone by unwinding the trail and resetting the heap, and the
-- next candidate is tried. The choice point is pushed only once a head
-- matches while candidates remain, with the marks from before that head,
-- so backtracking into it undoes the head as well as the body. The last
-- candidate runs as a single candidate, with no choice point at all.
--
-- Matching a head only binds cells, writes its fresh activation and builds
-- heap terms; it touches no tables, facts, scopes or constraints
-- (callers take this path only while no constraint watches a binding), so
-- the heap and trail marks are the whole of what a failed head changed.
shallowCandidates :: Machine -> Int -> Pred -> UArray Int Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Cont -> IO Step
shallowCandidates m !frame predicate ordinals !saved !h0 !tr0 !older !k !barrier !depth returnCont
  | k + 1 >= numElements ordinals = do
      -- Nothing would remain to retry: drop the reserved argument slots and
      -- run the last candidate exactly as a single one.
      setHeapTop s saved
      setHb s older
      tryClauseWithFrame m frame predicate (ordinals `unsafeAt` k) barrier depth returnCont
  | otherwise = do
      let !ordinal = ordinals `unsafeAt` k
          !clause = pClauses predicate ! ordinal
          !cont' = case returnCont of
            CReturn h g (Just _) d next | clTrustReturn clause -> CReturn h g Nothing d next
            _ -> returnCont
      base <-
        if clVars clause == 0 && isNothing (mSlotStats m)
          then pure 0
          else do
            b <- allocFrame s (clVars clause) (clInitSlots clause)
            recordSlots m False (clVars clause)
            pure b
      resume <- matchClauseHead m clause base
      if resume == streamFailed
        then do
          unwindTrail s tr0
          setHeapTop s h0
          shallowCandidates m frame predicate ordinals saved h0 tr0 older (k + 1) barrier depth returnCont
        else do
          writeSavedArgs s saved (pArity predicate)
          choice <- pushChoiceMarked m h0 tr0 (k + 1) (AltClauses predicate ordinals saved depth returnCont)
          let !barrier' = min barrier choice
          case clStream clause of
            Just stream | streamEnabled -> streamCode m stream resume 0 base barrier' depth cont'
            _ -> runGoals m (clBody clause) base barrier' depth cont'
  where
    !s = mStore m

-- | Match a clause's head against the argument registers: the offset of the
-- first body instruction of its stream (0 for a tree clause), or
-- 'streamFailed'.
matchClauseHead :: Machine -> Clause -> Int -> IO Int
matchClauseHead m clause base = case clStream clause of
  Just stream | streamEnabled -> do
    let !op = unsafeAt (csCode stream) 0
    if op >= opGetFirst && op <= opGetListFirst
      then streamHead m stream base 0
      else pure 0
  _ -> do
    ok <- matchHead m base (clHead clause) 0
    pure (if ok then 0 else streamFailed)

-- | The outcome of an if-then-else condition that is a single test which
-- cannot bind, raise or leave alternatives: @==@ or @!=@ between bound
-- slots and constants (both ground for @!=@), or an arithmetic comparison
-- whose operands both evaluate on the fast path, or @=@ between two
-- ground terms. Anything else is
-- 'Nothing' and runs through the general choice-point protocol, as does
-- every case the fast evaluators decline (errors included).
quickTest :: Machine -> Int -> Goal -> IO (Maybe Bool)
quickTest m base goal = case goal of
  GEquiv a b | simple a && simple b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    Just <$> equiv st wa wb
  -- Unifying two ground terms binds nothing: it is their identity.
  GUnify a b | simple a && simple b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    ga <- isGroundWord st wa
    gb <- if ga then isGroundWord st wb else pure False
    if ga && gb then Just <$> equiv st wa wb else pure Nothing
  GNeq a b | simple a && simple b -> do
    wa <- buildArg m base False a
    wb <- buildArg m base False b
    ga <- isGroundWord st wa
    gb <- if ga then isGroundWord st wb else pure False
    if ga && gb then Just . not <$> equiv st wa wb else pure Nothing
  GCmp op a b pa pb
    | planned pa && planned pb -> do
        qa <- runPlan st base pa
        qb <- if qa /= planMiss then runPlan st base pb else pure planMiss
        pure $ if qa /= planMiss && qb /= planMiss then Just (cmpAccepts op (compare qa qb)) else Nothing
    | otherwise -> do
        fa <- evalFast m base a
        qa <- readReg st rVAL
        fb <- if fa then evalFast m base b else pure False
        qb <- readReg st rVAL
        pure $ if fa && fb then Just (cmpAccepts op (compare qa qb)) else Nothing
  _ -> pure Nothing
  where
    st = mStore m
    simple p = case p of
      PSlot _ -> True
      PWord _ -> True
      _ -> False
    planned PlanNone = False
    planned _ = True

-- | Try one clause against the argument registers.
tryClause :: Machine -> Pred -> Int -> Int -> Int -> Cont -> IO Step
tryClause m = tryClauseWithFrame m 0

tryClauseWithFrame :: Machine -> Int -> Pred -> Int -> Int -> Int -> Cont -> IO Step
tryClauseWithFrame m frame predicate ordinal barrier depth cont = do
  let clause = pClauses predicate ! ordinal
      s = mStore m
  if clVars clause == 0 && isNothing (mSlotStats m)
    then enterClause m clause 0 barrier depth cont
    else do
      capacity <- tailFrame s frame cont
      if capacity >= clVars clause
        then do
          resetFrame s frame capacity (clInitSlots clause)
          recordSlots m True (clVars clause)
          enterClause m clause frame barrier depth cont
        else do
          base <- allocFrame s (clVars clause) (clInitSlots clause)
          recordSlots m False (clVars clause)
          enterClause m clause base barrier depth cont

recordSlots :: Machine -> Bool -> Int -> IO ()
recordSlots m reused count = case mSlotStats m of
  Nothing -> pure ()
  Just stats -> modifyIORef' stats $ \(allocated, reusedFrames, reusedCells) ->
    if reused then (allocated, reusedFrames + 1, reusedCells + count)
      else (allocated + 1, reusedFrames, reusedCells)
{-# INLINE recordSlots #-}

enterClause :: Machine -> Clause -> Int -> Int -> Int -> Cont -> IO Step
enterClause m clause base barrier depth cont = do
  let !cont' = case cont of
        CReturn h g (Just _) d next | clTrustReturn clause -> CReturn h g Nothing d next
        _ -> cont
  case clStream clause of
    Just stream | streamEnabled -> runStream m stream 0 base barrier depth cont'
    _ -> do
      ok <- matchHead m base (clHead clause) 0
      if ok
        then runGoals m (clBody clause) base barrier depth cont'
        else backtrack m
{-# INLINE enterClause #-}

matchHead :: Machine -> Int -> [Pattern] -> Int -> IO Bool
matchHead _ _ [] _ = pure True
matchHead m base (pattern : patterns) !i = do
  arg <- readArg (mStore m) i
  ok <- case pattern of
    PFirst k -> writeFirst (mStore m) (base + k) arg >> pure True
    PSlot k -> slotWord (mStore m) base k >>= \w -> unify (mStore m) w arg
    PWord w -> unify (mStore m) w arg
    _ -> unifyPattern m base pattern arg
  if ok then matchHead m base patterns (i + 1) else pure False

-- The first head occurrence is an unreferenced activation slot. Its value
-- can be installed without a binding transaction or trail entry.
writeFirst :: Store -> Int -> Word' -> IO ()
writeFirst s addr word = deref s word >>= writeCell s addr
{-# INLINE writeFirst #-}

-- | Build call arguments into the registers. Arithmetic in the positions
-- @evals@ (ascending; see 'pEvalArgs') is evaluated when ground; in every
-- other position it is built as data.
buildArgs :: Machine -> Int -> [Int] -> [Pattern] -> Int -> IO ()
buildArgs _ _ _ [] _ = pure ()
buildArgs m base evals (pattern : patterns) !i = do
  case pattern of
    PSlot k
      | base == 0 -> writeArg (mStore m) i (refWord k)
      | otherwise -> do
          let s = mStore m
              addr = base + k
          word <- readCell s addr
          -- Fuse the common copy into the argument register, avoiding a
          -- boxed intermediate result from the promotion branch.
          if word == refWord addr
            then operandAt s base k >>= writeArg s i
            else writeArg s i word
    PWord w -> writeArg (mStore m) i w
    _ -> buildArg m base evaluate pattern >>= writeArg (mStore m) i
  buildArgs m base evals' patterns (i + 1)
  where
    (evaluate, evals') = case evals of
      e : rest | e == i -> (True, rest)
      _ -> (False, evals)

-- | Evaluate arithmetic data already in the argument registers, in the
-- callee's numeric positions only.
normalizeArgs :: Machine -> [Int] -> IO ()
normalizeArgs m evals = forM_ evals $ \i -> do
  w <- readArg (mStore m) i
  normalizeWord m w >>= writeArg (mStore m) i

-- | Numeric positions of a dynamic predicate, from its declarations.
dynamicEvalArgs :: Machine -> PredKey -> [Int]
dynamicEvalArgs m key = case P.lookupPred key (mProgram m) of
  Just p -> [i | (i, True) <- zip [0 ..] (P.predEvalArgs p)]
  Nothing -> []

-- | Match a head pattern against a word, building only where the word is
-- an unbound variable.
unifyPattern :: Machine -> Int -> Pattern -> Word' -> IO Bool
unifyPattern m base pattern word = case pattern of
  PSlot i -> slotWord s base i >>= \w -> unify s w word
  -- An unreferenced fresh cell: no dereference, trail, occurs check or
  -- store record is needed. A self-reference stays a variable.
  PFirst i -> writeFirst s (base + i) word >> pure True
  PWord w -> unify s w word
  _ -> unifyCompound m base pattern word
  where
    s = mStore m
{-# INLINE unifyPattern #-}

unifyCompound :: Machine -> Int -> Pattern -> Word' -> IO Bool
unifyCompound m base pattern word = case pattern of
  PStruct functor children -> do
    d <- deref s word
    case tagOf d of
      t | t == tagRef -> do
            built <- buildArg m base False pattern
            -- PFirst denotes a newly introduced logical variable, even in
            -- a recycled frame. It cannot contain an incoming argument.
            -- Only repeated head variables/PWord operands can carry the
            -- target into the constructor. Physical address age no longer
            -- proves logical age after promotion and frame reuse.
            cyclic <- occursPattern s base (valOf d) pattern
            if cyclic then pure False else bind s (valOf d) built >> pure True
        | t == tagStr -> do
            f <- readCell s (valOf d)
            if funKey f /= functor then pure False else case children of
              [PFirst h, PFirst tl] -> do
                hd <- readCell s (valOf d + 1)
                tailWord <- readCell s (valOf d + 2)
                writeFirst s (base + h) hd
                writeFirst s (base + tl) tailWord
                pure True
              _ -> matchChildren (valOf d + 1) children
        | otherwise -> pure False
  PArith {} -> do
    built <- buildArg m base False pattern
    unify s built word
  _ -> unifyPattern m base pattern word
  where
    s = mStore m
    matchChildren _ [] = pure True
    matchChildren !i (child : rest) = do
      w <- readCell s i
      ok <- unifyPattern m base child w
      if ok then matchChildren (i + 1) rest else pure False

occursPattern :: Store -> Int -> Int -> Pattern -> IO Bool
occursPattern s base target pattern = case pattern of
  PFirst _ -> pure False
  PSlot i -> occursIn s target (refWord (base + i))
  PWord w -> occursIn s target w
  PStruct _ children -> anyChild children
  PArith _ _ children -> anyChild children
  where
    anyChild [] = pure False
    anyChild (child : rest) = do
      hit <- occursPattern s base target child
      if hit then pure True else anyChild rest

-- | Build a goal argument. With @normalize@, arithmetic structures whose
-- operands are ground numbers are evaluated, as the reference does for
-- user predicate calls.
buildArg :: Machine -> Int -> Bool -> Pattern -> IO Word'
buildArg m base normalize pattern = case pattern of
  PSlot i -> slotWord (mStore m) base i
  PFirst i -> do
    -- First-write head slots are otherwise uninitialised. A constructor
    -- for an unbound incoming argument introduces their variables here.
    writeCell (mStore m) (base + i) (refWord (base + i))
    slotWord (mStore m) base i
  PWord w -> pure w
  _ -> buildCompound m base normalize pattern
{-# INLINE buildArg #-}

-- Query roots and relocated plans retain stable cells. Activation operands
-- hold values; an unbound value acquires a stable variable only on escape.
slotWord :: Store -> Int -> Int -> IO Word'
slotWord s base offset
  | base == 0 = pure (refWord offset)
  | otherwise = operandAt s base offset
{-# INLINE slotWord #-}

-- A numeric result cannot retain a pointer to its target operand. Keeping
-- it local avoids promoting the counter temporary on every loop iteration.
numericTarget :: Machine -> Int -> Pattern -> IO Word'
numericTarget m base pattern = case pattern of
  PSlot i -> pure (refWord (base + i))
  PFirst i -> pure (refWord (base + i))
  _ -> buildArg m base False pattern
{-# INLINE numericTarget #-}

buildCompound :: Machine -> Int -> Bool -> Pattern -> IO Word'
buildCompound m base normalize pattern = case pattern of
  PStruct functor children -> buildStructure m base normalize functor children
  PArith functor op children -> do
    words' <- mapM (buildArg m base normalize) children
    evaluated <-
      if normalize
        then do
          operands <- mapM (evalWord m) words'
          pure $ case applyOp op operands of
            Right (Just value) -> Just value
            _ -> Nothing
        else pure Nothing
    case evaluated of
      Just value -> numberWord s value
      Nothing -> do
        bumpArithData s
        structure s functor words'
  _ -> buildArg m base normalize pattern
  where
    s = mStore m

-- | Build a constructor: reserve its cells, then fill each argument cell in
-- order (a nested constructor is built above its parent). The functor
-- carries the ground mark when every argument is ground.
--
-- An unbound activation variable met here gets its cell inside the
-- structure, as WAM's @unify_variable@ does in write mode: the argument
-- cell becomes the variable and the slot refers to it. That is the stable
-- cell 'operandAt' would otherwise allocate separately and bind the slot to.
-- Query roots (base 0) already name stable cells and keep 'slotWord'.
buildStructure :: Machine -> Int -> Bool -> Word' -> [Pattern] -> IO Word'
buildStructure m !base normalize !functor children = do
  let !s = mStore m
  addr <- reserveCells s (funArity functor + 1)
  ground <- fillArguments m base normalize (addr + 1) children True
  writeCell s addr (if ground then functor .|. groundBit else functor)
  pure (strWord addr)

fillArguments :: Machine -> Int -> Bool -> Int -> [Pattern] -> Bool -> IO Bool
fillArguments _ !_ !_ !_ [] !ground = pure ground
fillArguments m !base !normalize !i (child : rest) !ground = do
  let !s = mStore m
  g <- case child of
    PFirst k
      | base > 0 -> do
          writeCell s i (refWord i)
          writeCell s (base + k) (refWord i)
          pure False
    PSlot k
      | base > 0 -> do
          let !slot = base + k
          value <- readCell s slot
          if value == refWord slot
            then do
              -- An unbound local escapes into this argument. Redirecting the
              -- slot is an ordinary binding, trailed when an older choice
              -- point could restore its self-reference.
              writeCell s i (refWord i)
              bind s slot (refWord i)
              pure False
            else do
              writeCell s i value
              if ground then groundNowWord s value else pure False
    PWord w -> do
      writeCell s i w
      if ground then groundNowWord s w else pure False
    _ -> do
      w <- buildArg m base normalize child
      writeCell s i w
      if ground then groundNowWord s w else pure False
  fillArguments m base normalize (i + 1) rest g

structure :: Store -> Word' -> [Word'] -> IO Word'
structure = structureWord

-- | Evaluate arithmetic data inside call arguments once such data exists.
normalizeWord :: Machine -> Word' -> IO Word'
normalizeWord m w0 = do
  w <- deref s w0
  if tagOf w /= tagStr
    then pure w
    else do
      f <- readCell s (valOf w)
      let n = funArity f
      children <- forM [1 .. n] $ \i -> readCell s (valOf w + i) >>= deref s
      normalized <- mapM (normalizeWord m) children
      case IM.lookup (funKey f) (cpArith (mCore m)) of
        Just op -> do
          operands <- mapM (evalWord m) normalized
          case applyOp op operands of
            Right (Just value) -> numberWord s value
            _ -> rebuild f children normalized w
        Nothing -> rebuild f children normalized w
  where
    s = mStore m
    rebuild f children normalized w
      | and (zipWith (==) children normalized) = pure w
      | otherwise = structure s (funKey f) normalized

-- ─── backtracking ────────────────────────────────────────────────────────────

backtrack :: Machine -> IO Step
backtrack m = do
  top <- choiceTop m
  traceMsg ("backtrack B=" ++ show top)
  fired <- popGuardAbove m top
  case fired of
    Just (key, det, succeeded) ->
      if succeeded then backtrack m else raiseError m (DetError key det 0)
    Nothing -> backtrackChoice m top

backtrackChoice :: Machine -> Int -> IO Step
backtrackChoice m top =
  if top == 0
    then pure Stop
    else do
      let index = top - 1
          s = mStore m
      cs <- readIORef (mChoices m)
      let at = index * markStride
      unsafeRead (csMarks cs) (at + markTR) >>= unwindTrail s
      restoredHeap <- unsafeRead (csMarks cs) (at + markH)
      setHeapTop s restoredHeap
      -- Exported logical IDs must never retain addresses in the discarded
      -- suffix. Reflective builtins allocate fresh variables on each retry.
      modifyIORef' (mVarCells m) (IM.filter (< restoredHeap))
      unsafeRead (csMarks cs) (at + markScopes) >>= truncateScopes m
      unsafeRead (csTables cs) index >>= writeIORef (mTables m)
      unsafeRead (csDynamic cs) index >>= writeIORef (mDynamic m)
      unsafeRead (csAttrs cs) index >>= writeIORef (mAttrs m)
      unsafeRead (csStore cs) index >>= restoreConstraints m
      unsafeRead (csWatched cs) index >>= writeIORef (mWatched m)
      writeReg s rBOUND 0
      alt <- unsafeRead (csAlts cs) index
      case alt of
        AltClauses predicate ordinals saved depth cont -> do
          next <- unsafeRead (csMarks cs) (at + markNext)
          loadArgs s saved (pArity predicate)
          if next + 1 >= numElements ordinals
            then setChoiceTop m index >> refreshHb m
            else unsafeWrite (csMarks cs) (at + markNext) (next + 1)
          tryClause m predicate (ordinals `unsafeAt` next) index depth cont
        AltGoals goals base barrier depth cont -> do
          pop
          run m (CGoals goals base barrier depth cont)
        AltNot flag buffer cont -> do
          pop
          succeeded <- readIORef flag
          issues <- reverse <$> readIORef buffer
          if succeeded
            then raiseItems m (filter isDependency issues) (backtrack m)
            else
              if any isError issues || any isExhausted issues
                then raiseItems m issues (backtrack m)
                else run m cont
        AltIf counter elseGoals cont -> do
          pop
          issues <- readIORef counter
          case elseGoals of
            Just (goals, base, barrier, depth) | issues == 0 -> run m (CGoals goals base barrier depth cont)
            _ -> backtrack m
        AltLeaf items previous cont -> do
          pop
          leafItems m items previous cont
        AltLabel variables variable values cont -> do
          pop
          nativeLabelValues m variables variable values cont
        AltOptimize variables variable lower cost ref cont -> do
          pop
          nativeMinimumValues m variables variable lower cost ref cont
        AltCount results buffer target base _ cont -> do
          pop
          issues <- reverse <$> readIORef buffer
          case [e | e@(BranchError _) <- issues] of
            e:_ -> raiseItems m (filter isDependency issues ++ [e]) (backtrack m)
            [] -> raiseItems m issues $ do
              count <- readIORef results
              number <- numberWord s (NVInt count)
              wt <- buildArg m base False target
              ok <- unify s wt number
              if ok then run m cont else backtrack m
        AltFindAll results buffer target base _ cont -> do
          pop
          issues <- reverse <$> readIORef buffer
          collected <- reverse <$> readIORef results
          case [e | e@(BranchError _) <- issues] of
            (e : _) -> raiseItems m (filter isDependency issues ++ [e]) (backtrack m)
            [] -> raiseItems m issues $ do
              list <- rebuildList m collected
              wt <- buildArg m base False target
              ok <- unify s wt list
              if ok then run m cont else backtrack m
        AltTable fixRef -> do
          pop
          finishIteration m fixRef
        AltAnswers answers saved arity cont -> do
          pop
          consumeAnswers m answers saved arity cont
        AltRetract facts key saved cont -> do
          pop
          retractFacts m facts key saved cont
        AltBetween value hi saved cont -> do
          pop
          when (value < hi) $ () <$ pushChoice m (AltBetween (value + 1) hi saved cont)
          target <- readCell (mStore m) saved
          number <- numberWord (mStore m) (NVInt value)
          ok <- unify (mStore m) target number
          if ok then run m cont else backtrack m
        AltMinimize ref buffer cont -> do
          pop
          issues <- reverse <$> readIORef buffer
          mn <- readIORef ref
          if not (null issues)
            then raiseItems m issues (backtrack m)
            else case mnBest mn of
              Nothing -> backtrack m
              Just (_, bound, tables, dynamic, store, _, savedAttrs) -> do
                -- The old entry store must not record the writes that
                -- reconstruct an already-propagated winning state.
                writeReg s rCLP 0
                fresh <- newIORef IM.empty
                forM_ bound $ \(addr, copy) -> do
                  w <- rebuildCopyWith m True fresh copy
                  bind s addr w
                restoredAttrsList <- forM savedAttrs $ \(keyCopy, modsCopy) -> do
                  kw <- rebuildCopyWith m True fresh keyCopy >>= deref s
                  if tagOf kw == tagRef
                    then do
                      mods' <- traverse (rebuildCopyWith m True fresh) modsCopy
                      pure [(valOf kw, mods')]
                    else pure []
                rebuilt <- readIORef fresh
                previousCells <- readIORef (mVarCells m)
                let older = IM.filter (< mnEntryHeap mn) previousCells
                    copied = minimumCopyCells rebuilt (map snd bound)
                    restoredCells = IM.union copied older
                    restoredWatched = IS.fromList
                      [addr | ident <- IS.toList (CLP.stWatched store),
                        Just addr <- [IM.lookup ident restoredCells]]
                -- CpFresh identities survive, their old branch addresses
                -- do not. Rebuild watches from the shared copy map before
                -- the continuation can bind an escaped local variable.
                writeIORef (mVarCells m) restoredCells
                writeIORef (mTables m) tables
                writeIORef (mDynamic m) dynamic
                writeIORef (mAttrs m) (IM.fromList (concat restoredAttrsList))
                importConstraints m store
                writeIORef (mWatched m) restoredWatched
                refreshCLPFlag m
                -- The winner's store already holds these bindings.
                writeReg s rBOUND 0
                run m cont
        AltNative predicate kernel saved entryH entryTR d cont -> do
          outcome <- resumeClauseUnit s entryH entryTR d maxResolutionDepth kernel
          case outcome of
            Just (1, _, hasMore) -> do
              if hasMore
                then do
                  newH <- heapTop s
                  newTR <- trailTop s
                  unsafeWrite (csMarks cs) (at + markH) newH
                  unsafeWrite (csMarks cs) (at + markTR) newTR
                  setHb s newH
                else pop
              run m cont
            Just (0, _, _) -> do
              pop
              setHeapTop s saved
              backtrack m
            Just (3, _, _) -> do
              pop
              setHeapTop s saved
              raiseItems m [BranchExhausted] (backtrack m)
            _ -> do
              pop
              loadArgs s saved (pArity predicate)
              setHeapTop s saved
              entry <- choiceTop m
              callClausesInterpreted m 0 predicate entry d cont
        AltDynFacts key factsSeq saved arity cont -> do
          nextIdx <- unsafeRead (csMarks cs) (at + markNext)
          if nextIdx + 1 >= Seq.length factsSeq
            then pop
            else unsafeWrite (csMarks cs) (at + markNext) (nextIdx + 1)
          tryDynFact m key (Seq.index factsSeq nextIdx) saved arity cont
  where
    pop = do
      top <- choiceTop m
      setChoiceTop m (top - 1)
      refreshHb m

-- ─── findall copies ──────────────────────────────────────────────────────────

-- | Recover the logical-to-physical map of the winner's newly rebuilt
-- variables. Copy ordinals belong to one candidate-wide namespace; the
-- logical IDs remain the identities used by its constraint store.
minimumCopyCells :: IM.IntMap Int -> [Copy] -> IM.IntMap Int
minimumCopyCells rebuilt = go IM.empty
  where
    go !known [] = known
    go !known (copy : rest) = case copy of
      CpFresh ordinal (Just logical) -> case IM.lookup ordinal rebuilt of
        Just addr -> go (IM.insert logical addr known) rest
        Nothing -> go known rest
      CpFresh _ Nothing -> go known rest
      CpStruct _ children -> go known (children ++ rest)
      CpRef _ -> go known rest
      CpWord _ -> go known rest

copyOut :: Machine -> Int -> Word' -> IO Copy
copyOut m entryHeap word = do
  w <- deref (mStore m) word
  let !t = tagOf w
  if t /= tagRef && t /= tagStr
    then pure (CpWord w)
    else do
      fresh <- newIORef IM.empty
      copyOutWith m fresh entryHeap w

-- | Copy several roots in a shared variable namespace. A minimum winner
-- needs this across its saved bindings; findall uses 'copyOut' separately
-- for each solution, keeping each solution's fresh variables independent.
copyOutWith :: Machine -> IORef (IM.IntMap Int) -> Int -> Word' -> IO Copy
copyOutWith m fresh entryHeap word = do
  let go w0 = do
        w <- deref s w0
        case tagOf w of
          t | t == tagRef ->
                if valOf w < entryHeap
                  then pure (CpRef (valOf w))
                  else do
                    table <- readIORef fresh
                    logical <- logicalId s (valOf w)
                    case IM.lookup (valOf w) table of
                      Just k -> pure (CpFresh k logical)
                      Nothing -> do
                        let k = IM.size table
                        writeIORef fresh (IM.insert (valOf w) k table)
                        pure (CpFresh k logical)
            | t == tagStr -> do
                f <- readCell s (valOf w)
                children <- forM [1 .. funArity f] $ \i -> readCell s (valOf w + i) >>= go
                pure (CpStruct (funKey f) children)
            | otherwise -> pure (CpWord w)
  go word
  where
    s = mStore m

rebuildList :: Machine -> [Copy] -> IO Word'
rebuildList m copies = do
  items <- forM copies $ \copy -> case copy of
    CpWord w -> pure w
    CpRef addr -> pure (refWord addr)
    _ -> do
      fresh <- newIORef IM.empty
      rebuildCopyWith m False fresh copy
  foldM (\tl hd -> structure2 s (cpCons (mCore m)) hd tl) (cpNil (mCore m)) (reverse items)
  where
    s = mStore m

-- | Rebuild a copy on the heap; fresh variables share the supplied table.
-- With @keepNames@ a rebuilt variable takes back its original name: a
-- minimum winner's constraint store still refers to it by that name.
-- Findall solutions are independent copies and stay unnamed.
rebuildCopyWith :: Machine -> Bool -> IORef (IM.IntMap Int) -> Copy -> IO Word'
rebuildCopyWith m keepNames fresh copy = case copy of
  CpRef addr -> pure (refWord addr)
  CpWord w -> pure w
  CpFresh k logical -> do
    table <- readIORef fresh
    case IM.lookup k table of
      Just addr -> pure (refWord addr)
      Nothing -> do
        addr <- allocCells s 1
        case logical of
          Just v | keepNames -> nameCellAs s addr v
          _ -> pure ()
        writeIORef fresh (IM.insert k addr table)
        pure (refWord addr)
  CpStruct f children -> mapM (rebuildCopyWith m keepNames fresh) children >>= structure s f
  where
    s = mStore m

-- ─── arithmetic ──────────────────────────────────────────────────────────────

-- | Evaluate an expression when every operand is an immediate integer and
-- every intermediate result fits, leaving the value in the scratch
-- register and returning True; otherwise False, and the general evaluator
-- decides the outcome (including errors). Results stay unboxed.
evalFast :: Machine -> Int -> Expr -> IO Bool
evalFast m base expr = case expr of
  EImm i -> yield i
  EPat (PSlot i) -> immediate (refWord (base + i))
  EPat (PFirst i) -> immediate (refWord (base + i))
  EPat (PWord w) -> immediate w
  EOp op [a, b] -> do
    okA <- evalFast m base a
    if not okA
      then pure False
      else do
        x <- readReg s rVAL
        okB <- evalFast m base b
        if not okB
          then pure False
          else do
            y <- readReg s rVAL
            case op of
              OpPlus -> fits (x + y)
              OpMinus -> fits (x - y)
              OpMul
                | abs x < 2 ^ (30 :: Int) && abs y < 2 ^ (30 :: Int) -> yield (x * y)
                | otherwise -> pure False
              OpDiv -> if y == 0 then pure False else fits (x `div` y)
              OpMod -> if y == 0 then pure False else yield (x `mod` y)
              OpMin -> yield (min x y)
              OpMax -> yield (max x y)
              _ -> pure False
  EOp op [a] -> do
    okA <- evalFast m base a
    if not okA
      then pure False
      else do
        x <- readReg s rVAL
        case op of
          OpNeg -> fits (negate x)
          OpAbs -> fits (abs x)
          _ -> pure False
  _ -> pure False
  where
    s = mStore m
    yield v = writeReg s rVAL v >> pure True
    immediate w0 = do
      w <- deref s w0
      if tagOf w == tagInt then yield (valOf w) else pure False
    fits r = if r >= -(2 ^ (60 :: Int)) && r < 2 ^ (60 :: Int) then yield r else pure False

-- | Run a compiled plan ('exprPlan'), returning its immediate integer value,
-- or 'planMiss' when an operand is not an immediate integer or the result
-- leaves the bounds of 'evalFast'. A plan covers exactly the shapes whose
-- 'evalFast' outcome it reproduces, so a miss goes straight to the general
-- evaluator, which owns errors, bignums, floats and instantiation.
runPlan :: Store -> Int -> Plan -> IO Int
runPlan s base plan = case plan of
  PlanSlot i -> slotInt i
  PlanSI op i k -> do
    x <- slotInt i
    pure $! if x == planMiss then planMiss else planApply op x k
  PlanIS op k i -> do
    y <- slotInt i
    pure $! if y == planMiss then planMiss else planApply op k y
  PlanSS op i j -> do
    x <- slotInt i
    if x == planMiss
      then pure planMiss
      else do
        y <- slotInt j
        pure $! if y == planMiss then planMiss else planApply op x y
  PlanImm n -> pure n
  PlanNone -> pure planMiss
  where
    slotInt i = do
      w <- deref s (refWord (base + i))
      pure $! if tagOf w == tagInt then valOf w else planMiss
{-# INLINE runPlan #-}

evalExpr :: Machine -> Int -> Expr -> IO (Either SolveError (Maybe NumericValue))
evalExpr m base expr = case expr of
  EImm i -> pure (Right (Just (NVInt (toInteger i))))
  EBig n -> pure (Right (Just (NVInt n)))
  EFlt d -> pure (Right (Just (NVFloat d)))
  EPat pattern -> buildArg m base False pattern >>= evalWord m
  EOp op operands -> do
    r <- applyOp op <$> mapM (evalExpr m base) operands
    case r of
      Right (Just (NVFloat d)) | isNaN d -> Left . NotANumber <$> exprTerm m base expr
      _ -> pure r

-- | Evaluate a heap word as a number: immediate, boxed, or arithmetic data.
evalWord :: Machine -> Word' -> IO (Either SolveError (Maybe NumericValue))
evalWord m w0 = do
  w <- deref s w0
  case tagOf w of
    t | t == tagRef -> pure (Right Nothing)
      | t == tagInt -> pure (Right (Just (NVInt (toInteger (valOf w)))))
      | t == tagBox -> do
          value <- boxed s w
          case value of
            BInt n -> pure (Right (Just (NVInt n)))
            BFlt d -> pure (Right (Just (NVFloat d)))
            BStr _ -> Left . ExpectedNumber <$> exportFor m w
      | t == tagStr -> do
          f <- readCell s (valOf w)
          case IM.lookup (funKey f) (cpArith (mCore m)) of
            Just op -> do
              children <- forM [1 .. funArity f] $ \i -> readCell s (valOf w + i)
              r <- applyOp op <$> mapM (evalWord m) children
              case r of
                Right (Just (NVFloat d)) | isNaN d -> Left . NotANumber <$> exportFor m w
                _ -> pure r
            Nothing -> Left . ExpectedNumber <$> exportFor m w
      | otherwise -> Left . ExpectedNumber <$> exportFor m w
  where
    s = mStore m

-- | The reference evaluator's operator semantics over already evaluated
-- operands, including its error precedence.
applyOp :: ArithOp -> [Either SolveError (Maybe NumericValue)] -> Either SolveError (Maybe NumericValue)
applyOp op operands = do
  values <- sequence operands
  case (op, values) of
    (OpPlus, [a, b]) -> binary (+) (+) a b
    (OpMinus, [a, b]) -> binary (-) (-) a b
    (OpMul, [a, b]) -> binary (*) (*) a b
    (OpMin, [a, b]) -> binary min min a b
    (OpMax, [a, b]) -> binary max max a b
    (OpNeg, [a]) -> Right (fmap neg a)
    (OpAbs, [a]) -> Right (fmap absN a)
    (OpDiv, [a, b]) -> case (a, b) of
      (_, Just (NVInt 0)) -> Left DivisionByZero
      (_, Just (NVFloat 0)) -> Left DivisionByZero
      (Just (NVInt x), Just (NVInt y)) -> Right (Just (NVInt (x `div` y)))
      (Just x, Just y) -> Right (Just (NVFloat (numericDouble x / numericDouble y)))
      _ -> Right Nothing
    (OpMod, [a, b]) -> case (a, b) of
      (_, Just (NVInt 0)) -> Left DivisionByZero
      (Just (NVInt x), Just (NVInt y)) -> Right (Just (NVInt (x `mod` y)))
      (Just _, Just bad) -> Left (ExpectedInteger (numericTerm bad))
      _ -> Right Nothing
    (OpPow, [a, b]) -> case (a, b) of
      (_, Just (NVInt e)) | e < 0 -> Left (NegativeIntegerExponent e)
      (Just (NVInt x), Just (NVInt e)) -> Right (Just (NVInt (x ^ e)))
      (Just x, Just e) -> Right (Just (NVFloat (numericDouble x ** numericDouble e)))
      _ -> Right Nothing
    _ -> Right Nothing
  where
    binary iop fop a b = Right $ case (a, b) of
      (Just (NVInt x), Just (NVInt y)) -> Just (NVInt (iop x y))
      (Just x, Just y) -> Just (NVFloat (fop (numericDouble x) (numericDouble y)))
      _ -> Nothing
    neg (NVInt n) = NVInt (negate n)
    neg (NVFloat d) = NVFloat (negate d)
    absN (NVInt n) = NVInt (abs n)
    absN (NVFloat d) = NVFloat (abs d)

numberWord :: Store -> NumericValue -> IO Word'
numberWord s value = case value of
  NVInt n | fitsImmediate n -> pure (intWord (fromInteger n))
  NVInt n -> box s (BInt n)
  NVFloat d -> box s (BFlt d)

-- | The term of an expression with current bindings, for error reports.
exprTerm :: Machine -> Int -> Expr -> IO Term
exprTerm m base expr = case expr of
  EImm i -> pure (IntLit (toInteger i))
  EBig n -> pure (IntLit n)
  EFlt d -> pure (FloatLit d)
  EPat pattern -> buildArg m base False pattern >>= exportFor m
  EOp op operands -> Compound (opName op) <$> mapM (exprTerm m base) operands

opName :: ArithOp -> String
opName op = case op of
  OpPlus -> "plus"
  OpMinus -> "minus"
  OpMul -> "mul"
  OpDiv -> "div"
  OpMod -> "mod"
  OpPow -> "^"
  OpNeg -> "neg"
  OpAbs -> "abs"
  OpMin -> "min"
  OpMax -> "max"

-- Atoms, characters and strings compare lexicographically when both sides
-- are of the same kind; everything else compares numerically.
compareGoal :: Machine -> Int -> Expr -> Expr -> IO (Either SolveError Ordering)
compareGoal m base a b = do
  direct <- case (a, b) of
    (EPat pa, EPat pb) -> do
      wa <- buildArg m base False pa >>= deref s
      wb <- buildArg m base False pb >>= deref s
      case (tagOf wa, tagOf wb) of
        (ta, tb)
          | ta == tagAtm && tb == tagAtm -> do
              x <- atomName (symbols s) (valOf wa)
              y <- atomName (symbols s) (valOf wb)
              pure (Just (compare x y))
          | ta == tagChr && tb == tagChr -> pure (Just (compare (valOf wa) (valOf wb)))
          | ta == tagBox && tb == tagBox -> do
              x <- boxed s wa
              y <- boxed s wb
              pure $ case (x, y) of
                (BStr p, BStr q) -> Just (compare p q)
                _ -> Nothing
          | otherwise -> pure Nothing
    _ -> pure Nothing
  case direct of
    Just ordering -> pure (Right ordering)
    Nothing -> do
      ea <- evalExpr m base a
      eb <- evalExpr m base b
      case (ea, eb) of
        (Left err, _) -> pure (Left err)
        (_, Left err) -> pure (Left err)
        (Right Nothing, _) -> Left . InstantiationError <$> exprTerm m base a
        (_, Right Nothing) -> Left . InstantiationError <$> exprTerm m base b
        (Right (Just x), Right (Just y)) -> pure (Right (compareNumeric x y))
  where
    s = mStore m

cmpAccepts :: CmpOp -> Ordering -> Bool
cmpAccepts op ordering = case op of
  CmpGt -> ordering == GT
  CmpLt -> ordering == LT
  CmpGte -> ordering /= LT
  CmpLte -> ordering /= GT

-- ─── type checks ─────────────────────────────────────────────────────────────

typeCheck :: Machine -> Check -> Word' -> IO Bool
typeCheck m check w0 = do
  w <- deref s w0
  let tag = tagOf w
  case check of
    CkVar -> pure (tag == tagRef)
    CkNonvar -> pure (tag /= tagRef)
    CkGround -> isGroundWord s w
    CkInt -> boxedIs tag w (\b -> case b of BInt _ -> True; _ -> False) (tag == tagInt)
    CkFloat -> boxedIs tag w (\b -> case b of BFlt _ -> True; _ -> False) False
    CkNum -> boxedIs tag w (\b -> case b of BStr _ -> False; _ -> True) (tag == tagInt)
    CkStr -> boxedIs tag w (\b -> case b of BStr _ -> True; _ -> False) False
    CkAtom -> pure (tag == tagAtm)
    CkChar -> pure (tag == tagChr)
    CkList -> properList w
  where
    s = mStore m
    boxedIs tag w predicate immediate
      | tag == tagBox = predicate <$> boxed s w
      | otherwise = pure immediate
    properList w
      | w == cpNil (mCore m) = pure True
      | tagOf w == tagStr = do
          f <- readCell s (valOf w)
          if funKey f /= cpCons (mCore m)
            then pure False
            else readCell s (valOf w + 2) >>= deref s >>= properList
      | otherwise = pure False

-- ─── contracts ───────────────────────────────────────────────────────────────

-- | Signature selection with a call site's proof: the proven alternative
-- is taken without testing groundness and trusted arguments skip the sort
-- check.
selectSignatureWith :: Machine -> Pred -> Maybe Trust -> IO (Either SolveError (Maybe P.Signature))
selectSignatureWith m predicate trust = case (pDecls predicate, trust) of
  (sigs@(_ : _), Just (Trust k mask)) | k < length sigs -> do
    let sig = sigs !! k
    args <- mapM (readArg (mStore m)) [0 .. pArity predicate - 1]
    problem <- firstProblem
      [ checkSort i spec w
      | (i, spec, w, trusted) <- zip4 [1 ..] (P.sigArgs sig) args (mask ++ repeat False), not trusted ]
    pure (maybe (Right (Just sig)) Left problem)
  _ -> selectSignature m predicate
  where
    key = pKey predicate
    checkSort i (S.ArgSpec sort _) w = do
      ok <- sortMatches m sort w
      if ok then pure Nothing else Just . SortError key i sort <$> exportFor m w
    zip4 (a : as) (b : bs) (c : cs) (d : ds) = (a, b, c, d) : zip4 as bs cs ds
    zip4 _ _ _ _ = []

selectSignature :: Machine -> Pred -> IO (Either SolveError (Maybe P.Signature))
selectSignature m predicate = case pDecls predicate of
  [] -> pure (Right Nothing)
  sigs -> do
    args <- mapM (readArg s) [0 .. pArity predicate - 1]
    grounds <- mapM (isGroundWord s) args
    let inOk sig = and [g | (S.ArgSpec _ mode, g) <- zip (P.sigArgs sig) grounds, mode == S.ModeIn]
    case filter inOk sigs of
      (sig : _) -> do
        problem <- firstProblem [checkSort i spec w | (i, spec, w) <- zip3 [1 ..] (P.sigArgs sig) args]
        pure (maybe (Right (Just sig)) Left problem)
      [] -> case [i | sig <- take 1 sigs, (i, S.ArgSpec _ S.ModeIn, False) <- zip3 [1 ..] (P.sigArgs sig) grounds] of
        (i : _) -> Left . ModeError key i <$> exportFor m (args !! (i - 1))
        [] -> pure (Right Nothing)
  where
    s = mStore m
    key = pKey predicate
    checkSort i (S.ArgSpec sort _) w = do
      ok <- sortMatches m sort w
      if ok then pure Nothing else Just . SortError key i sort <$> exportFor m w

firstProblem :: [IO (Maybe SolveError)] -> IO (Maybe SolveError)
firstProblem [] = pure Nothing
firstProblem (check : rest) = do
  problem <- check
  case problem of
    Just err -> pure (Just err)
    Nothing -> firstProblem rest

sortMatches :: Machine -> S.Sort -> Word' -> IO Bool
sortMatches m sort w0 = do
  w <- deref s w0
  let tag = tagOf w
  if tag == tagRef
    then pure True
    else case sort of
      S.SAny -> pure True
      S.SNone -> pure True
      S.SInt -> boxedIs tag w (\b -> case b of BInt _ -> True; _ -> False) (tag == tagInt)
      S.SFloat -> boxedIs tag w (\b -> case b of BFlt _ -> True; _ -> False) False
      S.SNum -> boxedIs tag w (\b -> case b of BStr _ -> False; _ -> True) (tag == tagInt)
      S.SStr -> boxedIs tag w (\b -> case b of BStr _ -> True; _ -> False) False
      S.SChar -> pure (tag == tagChr)
      S.SAtom -> pure (tag == tagAtm)
      S.SList element
        | w == cpNil (mCore m) -> pure True
        | tag == tagStr -> do
            f <- readCell s (valOf w)
            if funKey f /= cpCons (mCore m)
              then pure False
              else do
                hd <- readCell s (valOf w + 1)
                tl <- readCell s (valOf w + 2)
                okHead <- sortMatches m element hd
                if okHead then sortMatches m sort tl else pure False
        | otherwise -> pure False
  where
    s = mStore m
    boxedIs tag w predicate immediate
      | tag == tagBox = predicate <$> boxed s w
      | otherwise = pure immediate

checkOutputs :: Machine -> PredKey -> P.Signature -> [Word'] -> IO (Maybe SolveError)
checkOutputs m key signature args =
  firstProblem [check i spec w | (i, spec, w) <- zip3 [1 ..] (P.sigArgs signature) args]
  where
    s = mStore m
    check i (S.ArgSpec sort mode) w = do
      ground <- if mode == S.ModeOut then isGroundWord s w else pure True
      if not ground
        then Just . OutputModeError key i <$> exportTerm s w
        else do
          ok <- sortMatches m sort w
          if ok then pure Nothing else Just . SortError key i sort <$> exportFor m w

commitsAfterSuccess :: Machine -> Pred -> Maybe P.Signature -> IO Bool
commitsAfterSuccess m predicate signature = case signature of
  Just sig -> pure (P.sigDet sig == S.Det || P.sigDet sig == S.Semidet)
  Nothing -> case pSwitch predicate of
    Nothing -> pure False
    Just positions -> switchGround (mStore m) positions

-- | Are the switch arguments ground? Immediate words answer at once.
switchGround :: Store -> [Int] -> IO Bool
switchGround _ [] = pure True
switchGround s (i : rest) = do
  w <- readArg s i
  ok <- case tagOf w of
    t | t == tagInt || t == tagAtm || t == tagChr || t == tagBox -> pure True
      | otherwise -> isGroundWord s w
  if ok then switchGround s rest else pure False

-- ─── exchange with the public state ──────────────────────────────────────────

-- | Export a term: query variables by position, any other variable by its
-- stable name, which it receives here if it has none yet.
exportFor :: Machine -> Word' -> IO Term
exportFor m word = do
  let n = cpQueryVars (mCore m)
      s = mStore m
  names <- newIORef (IM.fromList [(i, i) | i <- [0 .. n - 1]])
  next <- newIORef =<< freshId s
  term <- exportTermWith s True names next word
  -- Remember where each exported variable lives for the constraint store.
  seen <- readIORef names
  when (IM.size seen > n) $
    modifyIORef' (mVarCells m) (\cells' -> IM.foldlWithKey' (\acc addr ident -> if ident < n then acc else IM.insert ident addr acc) cells' seen)
  pure term

-- | The immutable solver state of the current answer: query variables bound
-- to fully dereferenced terms, internal variables numbered after them.
exportState :: Machine -> IO SolverState
exportState m = do
  let n = cpQueryVars (mCore m)
      s = mStore m
  names <- newIORef (IM.fromList [(i, i) | i <- [0 .. n - 1]])
  next <- newIORef =<< freshId s
  bindings <- forM [0 .. n - 1] $ \i -> do
    term <- exportTermWith s True names next (refWord i)
    pure (i, term)
  attrs <- readIORef (mAttrs m)
  exportedAttrs <-
    if IM.null attrs
      then pure Map.empty
      else do
        pairs <- forM (IM.toList attrs) $ \(addr, mods) -> do
          w <- deref s (refWord addr)
          if tagOf w == tagRef && valOf w == addr
            then do
              varTerm <- exportTermWith s True names next (refWord addr)
              case varTerm of
                Var vid -> forM (Map.toList mods) $ \(modName, valW) -> do
                  valTerm <- exportTermWith s True names next valW
                  pure ((vid, modName), valTerm)
                _ -> pure []
            else pure []
        pure (Map.fromList (concat pairs))
  fresh <- readIORef next
  store <- constraintSnapshot m
  tables <- readIORef (mTables m)
  dynamic <- readIORef (mDynamic m)
  dynamicExport <- Map.traverseWithKey (\k -> mapM (dynFactToTerm m k) . toList) dynamic
  let subst = IM.fromList [(i, term) | (i, term) <- bindings, term /= Var i]
      base = initialState fresh
      st0 =
        base
          { ssStore = store {CLP.stSubst = IM.union subst (CLP.stSubst store)},
            ssAttributes = exportedAttrs,
            ssTables = tables,
            ssDynamic = dynamicExport
          }
      residuals =
        if Map.null exportedAttrs
          then []
          else Reference.computeResidualGoals (mProgram m) [0 .. n - 1] st0
  pure st0 {ssResidualGoals = residuals}

-- | Export a goal for @call/N@ and the leaf builtins: distinct unbound
-- cells become variables @0, 1, ...@ whose words the alias table records.
exportGoal :: Machine -> IORef (IM.IntMap Word') -> Word' -> IO Term
exportGoal m aliases w0 = do
  w <- deref s w0
  case tagOf w of
    t | t == tagRef -> do
          table <- readIORef aliases
          case [v | (v, word) <- IM.toList table, word == w] of
            (v : _) -> pure (Var v)
            [] -> do
              let v = IM.size table
              writeIORef aliases (IM.insert v w table)
              pure (Var v)
      | t == tagStr -> do
          f <- readCell s (valOf w)
          (name, arity) <- functorName (symbols s) (funId f)
          children <- forM [1 .. arity] $ \i -> readCell s (valOf w + i) >>= exportGoal m aliases
          pure (Compound name children)
      | otherwise -> exportTerm s w
  where
    s = mStore m

showValue :: Term -> String
showValue (StrLit str) = str
showValue t = show t


-- ─── tabling ─────────────────────────────────────────────────────────────────

-- | The canonical form of the saved call with current bindings, and the
-- number of its free variables.
canonicalCall :: Machine -> String -> Int -> Int -> IO (Term, Int)
canonicalCall m name saved arity = do
  args <- forM [0 .. arity - 1] $ \i -> readCell (mStore m) (saved + i) >>= exportFor m
  let (answer, vars) = canonicalize emptySubst (if null args then Atom name else Compound name args)
  pure (answer, length vars)

-- | A call to a tabled predicate: contracts as for an ordinary call, then
-- the reference's variant table and linear fixpoint.
callTabled :: Machine -> Pred -> Cont -> IO Step
callTabled m predicate cont0 = do
  let s = mStore m
      key = pKey predicate
      n = pArity predicate
  top <- heapTop s
  limit <- readReg s rGCLIM
  cont <- if top > limit then collect m cont0 n else pure cont0
  selected <- selectSignature m predicate
  case selected of
    Left err -> raiseError m err
    Right signature -> do
      commits <- commitsAfterSuccess m predicate signature
      let required = case signature of
            Just sig | P.sigDet sig == S.Det -> Just S.Det
            Just sig | P.sigDet sig == S.Multi -> Just S.Multi
            _ -> Nothing
      checked <- case signature of
        Just sig -> do
          args <- mapM (readArg s) [0 .. n - 1]
          pure (Just (key, sig, args))
        Nothing -> pure Nothing
      let depth = contDepth cont + 1
      entry <- choiceTop m
      guardBase <- guardTop m
      forM_ required (pushGuard m key)
      let hasGuard = required /= Nothing
          returnCont = case (commits || hasGuard, checked) of
            (False, Nothing) -> cont
            _ -> CReturn (if commits then entry else -1) (if commits || hasGuard then guardBase else -1) checked (contDepth cont) cont
      saved <- saveArgs s n
      (callKey, _) <- canonicalCall m (fst key) saved n
      constrained <- callConstrained m saved n
      tables <- readIORef (mTables m)
      if constrained
        then do
          loadArgs s saved n
          callClauses m predicate entry depth returnCont
        else case Map.lookup callKey tables of
          Just te
            | teComplete te ->
                raiseItems m [BranchExhausted | teTruncated te] (consumeAnswers m (teAnswers te) saved n returnCont)
            | otherwise ->
                raiseItems m [ConsumedIncomplete callKey] (consumeAnswers m (teAnswers te) saved n returnCont)
          Nothing -> do
            issues <- newIORef []
            let delta = P.lookupPredOrDefault key (mProgram m) >>= \source -> Delta.recursiveClauses (mProgram m) source callKey
            fixRef <- newIORef Fix
              { fxKey = callKey, fxPred = predicate, fxArgs = saved, fxDepth = depth,
                fxTables = tables, fxInitialTables = tables, fxDeltaClauses = delta, fxDelta = [],
                fxAnswers = [], fxSet = Set.empty, fxIteration = 0, fxFound = [],
                fxCompleted = Map.empty, fxIssues = issues, fxCont = returnCont, fxUnsafe = False, fxCompletedMark = 0 }
            startIteration m fixRef

-- | Does the saved call mention a constrained variable?
callConstrained :: Machine -> Int -> Int -> IO Bool
callConstrained m saved arity = do
  attrs <- readIORef (mAttrs m)
  hasAttr <-
    if IM.null attrs
      then pure False
      else do
        vars <- concat <$> forM [0 .. arity - 1] (\i -> readCell (mStore m) (saved + i) >>= nativeTermVars (mStore m))
        pure (any (\w -> IM.member (valOf w) attrs) vars)
  if hasAttr
    then pure True
    else do
      current <- readIORef (mCLP m)
      case current of
        Nothing -> pure False
        Just (kernel, _) -> do
          watched <- Mutable.watched kernel
          args <- forM [0 .. arity - 1] $ \i -> readCell (mStore m) (saved + i) >>= exportFor m
          pure (any (`IS.member` watched) (concatMap S.termVarIds args))

-- | One fixpoint iteration. Proven linear recursion consumes only the last
-- round's fresh answers; other shapes retain the complete partial table.
startIteration :: Machine -> IORef Fix -> IO Step
startIteration m fixRef = do
  fx <- readIORef fixRef
  let s = mStore m
      visible = case fxDeltaClauses fx of Just _ -> fxDelta fx; Nothing -> fxAnswers fx
      partial = TableEntry False False visible (fxSet fx)
  writeIORef (mTables m) (Map.insert (fxKey fx) partial (fxTables fx))
  issues <- newIORef []
  (mark, _) <- readIORef (mCompletedLog m)
  writeIORef fixRef fx {fxFound = [], fxCompleted = Map.empty, fxIssues = issues, fxCompletedMark = mark}
  sentinel <- pushChoice m (AltTable fixRef)
  pushScope m (SBuffer issues)
  loadArgs s (fxArgs fx) (pArity (fxPred fx))
  if fxDepth fx > maxResolutionDepth
    then raiseItems m [BranchExhausted] (backtrack m)
    else case fxDeltaClauses fx of
      Just recursive | fxIteration fx > 0 -> case recursive of
        [] -> backtrack m
        [ordinal] -> tryClause m (fxPred fx) ordinal (sentinel + 1) (fxDepth fx) (CExitTable fixRef)
        ordinal : more -> do
          saved <- saveArgs s (pArity (fxPred fx))
          let ordinals = IA.listArray (0, length more) (ordinal : more)
          choice <- pushChoice m (AltClauses (fxPred fx) ordinals saved (fxDepth fx) (CExitTable fixRef))
          tryClause m (fxPred fx) ordinal (min (sentinel + 1) choice) (fxDepth fx) (CExitTable fixRef)
      _ -> callClauses m (fxPred fx) (sentinel + 1) (fxDepth fx) (CExitTable fixRef)

-- | The inner search of an iteration is exhausted; the state is back at the
-- call entry.
finishIteration :: Machine -> IORef Fix -> IO Step
finishIteration m fixRef = do
  fx <- readIORef fixRef
  issues <- reverse <$> readIORef (fxIssues fx)
  let extracted = reverse (fxFound fx)
      fresh = dedup (fxSet fx) extracted
      answers' = fxAnswers fx ++ fresh
      set' = foldr (\(a, _) -> Set.insert a) (fxSet fx) fresh
      deps = nubTerms [k | ConsumedIncomplete k <- issues, k /= fxKey fx]
      others = [i | i@(BranchError _) <- issues] ++ [BranchExhausted | any isExhausted issues]
      -- Complete entries of 'fxTables' are kept by the right operand.
      tables' = Map.union (fxCompleted fx) (Map.delete (fxKey fx) (fxTables fx))
      converged = null fresh
      gaveUp = fxIteration fx >= maxTableIterations
      deltaIssue = case fxDeltaClauses fx of
        Just _ -> not (null deps) || not (null others)
        Nothing -> False
  if deltaIssue
    then do
      -- The buffered round has produced no public items. Resource limits or
      -- a foreign incomplete table can make skipped old derivations visible,
      -- so restart from the exact entry tables using the general evaluator.
      writeIORef fixRef fx
        {fxTables = fxInitialTables fx, fxDeltaClauses = Nothing, fxDelta = [],
         fxAnswers = [], fxSet = Set.empty, fxIteration = 0, fxUnsafe = False}
      startIteration m fixRef
    else if fxUnsafe fx
    then do
      writeIORef (mTables m) (fxTables fx)
      loadArgs (mStore m) (fxArgs fx) (pArity (fxPred fx))
      entry <- choiceTop m
      callClauses m (fxPred fx) entry (fxDepth fx) (fxCont fx)
    else if converged || gaveUp
    then do
      let tables'' =
            if null deps
              then Map.insert (fxKey fx) (TableEntry True (not converged) answers' set') tables'
              else tables'
      writeIORef (mTables m) tables''
      when (null deps) $
        modifyIORef' (mCompletedLog m) (\(len, xs) -> (len + 1, (fxKey fx, TableEntry True (not converged) answers' set') : xs))
      raiseItems m (map ConsumedIncomplete deps ++ others ++ [BranchExhausted | gaveUp])
        (consumeAnswers m answers' (fxArgs fx) (pArity (fxPred fx)) (fxCont fx))
    else do
      writeIORef fixRef fx {fxTables = tables', fxAnswers = answers', fxSet = set', fxDelta = fresh, fxIteration = fxIteration fx + 1}
      startIteration m fixRef
  where
    dedup _ [] = []
    dedup seen ((a, n) : rest)
      | Set.member a seen = dedup seen rest
      | otherwise = (a, n) : dedup (Set.insert a seen) rest
    nubTerms = foldr (\k acc -> if k `elem` acc then acc else k : acc) [] . reverse

-- | Consume table answers in order: each instantiates fresh variables and
-- unifies with the saved call.
consumeAnswers :: Machine -> [(Term, Int)] -> Int -> Int -> Cont -> IO Step
consumeAnswers m answers saved arity cont = case answers of
  [] -> backtrack m
  ((answer, count) : rest) -> do
    unless (null rest) $ () <$ pushChoice m (AltAnswers rest saved arity cont)
    let s = mStore m
    block <- allocSlots s (max 1 count)
    table <- newIORef (IM.fromList [(v, refWord (block + v)) | v <- [0 .. count - 1]])
    let args = case answer of Compound _ as -> as; _ -> []
    ok <- unifyArgs s table 0 args
    if ok then run m cont else backtrack m
  where
    unifyArgs _ _ _ [] = pure True
    unifyArgs s table i (term : rest) = do
      w <- importTermWords s table term
      cell <- readCell s (saved + i)
      ok <- unify s cell w
      if ok then unifyArgs s table (i + 1) rest else pure False

dynFactToTerm :: Machine -> PredKey -> DynFact -> IO (Term, Int)
dynFactToTerm m (name, _) df = case df of
  DFImm1 w0 -> do
    t0 <- exportTerm (mStore m) w0
    pure (Compound name [t0], 0)
  DFImm2 w0 w1 -> do
    let s = mStore m
    t0 <- exportTerm s w0
    t1 <- exportTerm s w1
    pure (Compound name [t0, t1], 0)
  DFTerm t n -> pure (t, n)

consumeDynFacts :: Machine -> PredKey -> Seq.Seq DynFact -> Int -> Int -> Int -> Cont -> IO Step
consumeDynFacts m key factsSeq !idx !saved !arity cont
  | idx >= Seq.length factsSeq = backtrack m
  | otherwise = do
      when (idx + 1 < Seq.length factsSeq) $ do
        _ <- pushChoice m (AltDynFacts key factsSeq saved arity cont)
        pure ()
      tryDynFact m key (Seq.index factsSeq idx) saved arity cont

tryDynFact :: Machine -> PredKey -> DynFact -> Int -> Int -> Cont -> IO Step
tryDynFact m _ df !saved !_ cont = do
  let !s = mStore m
  case df of
    DFImm1 w0 -> do
      c0 <- readCell s saved
      ok <- unify s c0 w0
      if ok then run m cont else backtrack m
    DFImm2 w0 w1 -> do
      c0 <- readCell s saved
      ok0 <- unify s c0 w0
      if not ok0
        then backtrack m
        else do
          c1 <- readCell s (saved + 1)
          ok1 <- unify s c1 w1
          if ok1 then run m cont else backtrack m
    DFTerm answer count -> do
      block <- allocSlots s (max 1 count)
      table <- newIORef (IM.fromList [(v, refWord (block + v)) | v <- [0 .. count - 1]])
      let args = case answer of Compound _ as -> as; _ -> []
          unifyArgs _ [] = pure True
          unifyArgs !i (term : rest) = do
            w <- importTermWords s table term
            cell <- readCell s (saved + i)
            ok <- unify s cell w
            if ok then unifyArgs (i + 1) rest else pure False
      ok <- unifyArgs 0 args
      if ok then run m cont else backtrack m

drainDynamicFindAll :: Machine -> PredKey -> Seq.Seq DynFact -> Int -> [Pattern] -> IORef [Copy] -> Pattern -> Int -> Int -> IO Step
drainDynamicFindAll m key factsSeq !base patterns results template !faBase !entryHeap = case (patterns, template) of
  ([PFirst s0], PSlot ts0) | base == faBase && s0 == ts0 -> fastSlot1 s0
  ([PSlot s0], PSlot ts0) | base == faBase && s0 == ts0 -> do
    let !s = mStore m
    w <- readCell s (base + s0) >>= deref s
    if tagOf w == tagRef && valOf w >= entryHeap
      then fastSlot1 s0
      else generalLoop
  _ -> generalLoop
  where
    !s = mStore m
    !len = Seq.length factsSeq
    fastSlot1 !_ = do
      let go !i
            | i >= len = backtrack m
            | otherwise = case Seq.index factsSeq i of
                DFImm1 w0 -> do
                  modifyIORef' results (CpWord w0 :)
                  go (i + 1)
                _ -> generalFrom i
      go 0
    generalLoop = generalFrom 0
    generalFrom !startIdx = do
      buildArgs m base (dynamicEvalArgs m key) patterns 0
      let !arity = length patterns
      saved <- saveArgs s arity
      h0 <- heapTop s
      tr0 <- trailTop s
      olderHb <- hb s
      setHb s h0
      let loop !i
            | i >= len = do
                setHb s olderHb
                setHeapTop s saved
                backtrack m
            | otherwise = do
                ok <- matchOne (Seq.index factsSeq i) saved
                when ok $ do
                  hAfter <- heapTop s
                  word <- buildArg m faBase False template
                  copy <- copyOut m 0 word
                  setHeapTop s hAfter
                  modifyIORef' results (copy :)
                unwindTrail s tr0
                setHeapTop s h0
                loop (i + 1)
      loop startIdx
    matchOne df !saved = case df of
      DFImm1 w0 -> readCell s saved >>= \c0 -> unify s c0 w0
      DFImm2 w0 w1 -> do
        c0 <- readCell s saved
        ok0 <- unify s c0 w0
        if not ok0
          then pure False
          else readCell s (saved + 1) >>= \c1 -> unify s c1 w1
      DFTerm answer count -> do
        block <- allocSlots s (max 1 count)
        table <- newIORef (IM.fromList [(v, refWord (block + v)) | v <- [0 .. count - 1]])
        let args = case answer of Compound _ as -> as; _ -> []
            unifyArgs _ [] = pure True
            unifyArgs !i (term : rest) = do
              w <- importTermWords s table term
              cell <- readCell s (saved + i)
              ok <- unify s cell w
              if ok then unifyArgs (i + 1) rest else pure False
        unifyArgs 0 args

-- | Retract alternatives: each fact that unifies with the saved term is
-- removed from the facts as they were when the retract began.
retractFacts :: Machine -> [(Int, Term, Int)] -> PredKey -> Int -> Cont -> IO Step
retractFacts m facts key saved cont = case facts of
  [] -> backtrack m
  ((index, fact, count) : rest) -> do
    unless (null rest) $ () <$ pushChoice m (AltRetract rest key saved cont)
    let s = mStore m
    block <- allocSlots s (max 1 count)
    table <- newIORef (IM.fromList [(v, refWord (block + v)) | v <- [0 .. count - 1]])
    imported <- importTermWords s table fact
    target <- readCell s saved
    ok <- unify s target imported
    if ok
      then do
        modifyIORef' (mDynamic m) (Map.adjust (Seq.deleteAt index) key)
        run m cont
      else backtrack m

-- | Trace-mode self check after a collection.
checkInvariants :: Machine -> Cont -> IO ()
checkInvariants m cont = do
  let s = mStore m
  top <- heapTop s
  arr <- cellsPtr s
  forM_ [0 .. top - 1] $ \a -> do
    w <- peekAt arr a
    when ((tagOf w == tagRef || tagOf w == tagStr) && (valOf w < 0 || valOf w >= top)) $
      traceMsg ("INVARIANT: cell " ++ show a ++ " points outside the heap: " ++ show w)
  tr <- trailPtr s
  trTop <- trailTop s
  let walk i
        | i < 0 = pure ()
        | otherwise = do
            e <- peekAt tr i
            let addr = e `div` 2
            when (addr >= top) (traceMsg ("INVARIANT: trail entry " ++ show i ++ " -> dead cell " ++ show addr))
            w <- if addr < top then peekAt arr addr else pure 0
            when (addr < top && even e && w == refWord addr) (traceMsg ("INVARIANT: trail entry " ++ show i ++ " for unbound cell " ++ show addr))
            walk (if odd e then i - 2 else i - 1)
  walk (trTop - 1)
  choiceTop <- choiceTop m
  choices <- forM [0 .. choiceTop - 1] (readChoice m)
  let hs = map chH choices
      trs = map chTR choices
  when (hs /= IM.elems (IM.fromList (zip [0 :: Int ..] hs)) || or (zipWith (>) hs (drop 1 hs))) (traceMsg ("INVARIANT: choice H marks not ascending " ++ show hs))
  when (or (zipWith (>) trs (drop 1 trs)) || any (> trTop) trs) (traceMsg ("INVARIANT: choice trail marks wrong " ++ show trs ++ " top " ++ show trTop))
  let checkCont c = case c of
        CGoals _ base _ _ next -> checkBase base >> checkCont next
        CReturn _ _ _ _ next -> checkCont next
        CExitIf _ _ base _ _ next -> checkBase base >> checkCont next
        CExitFindAll _ _ _ base _ _ -> checkBase base
        CExitMinimize _ base _ -> checkBase base
        CStream _ _ base _ _ _ _ next -> checkBase base >> checkCont next
        CLabel _ next -> checkCont next
        CMinNode _ _ _ _ next -> checkCont next
        _ -> pure ()
      checkBase base = when (base > 0) $ do
        marker <- peekAt arr (base - 1)
        unless (tagOf marker == tagFun) (traceMsg ("INVARIANT: block base " ++ show base ++ " has no marker: " ++ show marker))
      checkAlt alt = case alt of
        AltClauses _ _ _ _ c -> checkCont c
        AltGoals _ base _ _ c -> checkBase base >> checkCont c
        AltNot _ _ c -> checkCont c
        AltIf _ e c -> forM_ e (\(_, base, _, _) -> checkBase base) >> checkCont c
        AltCount _ _ _ base _ c -> checkBase base >> checkCont c
        AltFindAll _ _ _ base _ c -> checkBase base >> checkCont c
        AltLeaf _ _ c -> checkCont c
        AltAnswers _ _ _ c -> checkCont c
        AltRetract _ _ _ c -> checkCont c
        AltBetween _ _ _ c -> checkCont c
        AltMinimize _ _ c -> checkCont c
        _ -> pure ()
  checkCont cont
  forM_ choices (checkAlt . chAlt)
  traceMsg "GC checked"

-- ─── collection ──────────────────────────────────────────────────────────────

collectionWorkspace :: Machine -> Int -> Int -> IO GCWorkspace
collectionWorkspace m top trailLen = do
  previous <- readIORef (mGCWorkspace m)
  workspace <- case previous of
    Nothing -> allocate (top + 1) (trailLen + 1)
    Just old -> do
      capacity <- getNumElements (gcForward old)
      trailCapacity <- getNumElements (gcTrailForward old)
      if top < capacity
        then if trailLen < trailCapacity
          then pure old
          else do
            trailForward <- newArray_ (0, max (trailLen + 1) (trailCapacity * 2) - 1)
            pure old {gcTrailForward = trailForward}
        else allocate (max (top + 1) (capacity * 2)) (max (trailLen + 1) trailCapacity)
  writeIORef (mGCWorkspace m) (Just workspace)
  pure workspace
  where
    allocate capacity trailCapacity = GCWorkspace
      <$> newArray_ (0, capacity - 1)
      <*> newArray_ (0, trailCapacity - 1)

-- | Mark-compact collection of the cell store at a call boundary. Roots are
-- the first @nargs@ argument registers, the current continuation, every
-- choice point's alternatives and continuation, and findall results. Live
-- cells slide down in address order, so every age relation survives; the
-- control records are rebuilt with forwarded addresses and the trail keeps
-- only entries for live cells.
collect :: Machine -> Cont -> Int -> IO Cont
collect m cont nargs = do
  let s = mStore m
      queryCells = max 1 (cpQueryVars (mCore m))
  top <- heapTop s
  traceMsg ("GC at H=" ++ show top)
  arr <- cellsPtr s
  trailLen <- trailTop s
  workspace <- collectionWorkspace m top trailLen
  -- The bitmaps are small and newArray clears them in bulk. Reusing them
  -- would require a slower bit-by-bit clear; reuse the word-sized arrays.
  marks <- newArray (0, top) False :: IO (IOUArray Int Bool)
  streamBasesRef <- newIORef IS.empty
  -- Slot zero is the stack height, kept unboxed just like the addresses.
  stackRef <- newIORef =<< (newArray (0, 4095) 0 :: IO (IOUArray Int Int))
  let push a = do
        st <- readIORef stackRef
        i <- unsafeRead st 0
        size <- getNumElements st
        st' <-
          if i + 1 < size
            then pure st
            else do
              grown <- newArray (0, size * 2 - 1) 0
              forM_ [0 .. i] $ \j -> unsafeRead st j >>= unsafeWrite grown j
              writeIORef stackRef grown
              pure grown
        unsafeWrite st' (i + 1) a
        unsafeWrite st' 0 (i + 1)
      markCell a = do
        seen <- unsafeRead marks a
        if seen then pure () else unsafeWrite marks a True >> push a
      markStructure a = do
        seen <- unsafeRead marks a
        if seen
          then pure ()
          else do
            f <- peekAt arr a
            unsafeWrite marks a True
            forM_ [a + 1 .. a + funArity f] markCell
      markWord w
        | tagOf w == tagRef = markCell (valOf w)
        | tagOf w == tagStr = markStructure (valOf w)
        | otherwise = pure ()
      drain = do
        st <- readIORef stackRef
        i <- unsafeRead st 0
        if i == 0
          then pure ()
          else do
            a <- unsafeRead st i
            unsafeWrite st 0 (i - 1)
            w <- peekAt arr a
            if tagOf w == tagRef
              then (if valOf w /= a then markCell (valOf w) else pure ())
              else if tagOf w == tagStr then markStructure (valOf w) else pure ()
            drain
      markCont c = case c of
        CDone -> pure ()
        CGoals goals base _ _ next -> Liveness.visitGoals markWord base goals >> markCont next
        CReturn _ _ check _ next -> do
          forM_ (maybe [] (\(_, _, ws) -> ws) check) markWord
          markCont next
        CExitIf _ goals base _ _ next -> Liveness.visitGoals markWord base goals >> markCont next
        CExitNot _ _ _ -> pure ()
        CExitCount {} -> pure ()
        CExitFindAll _ results template base _ _ -> Liveness.visitPattern markWord base template >> markResults results
        CExitTable fixRef -> do
          fx <- readIORef fixRef
          forM_ [fxArgs fx .. fxArgs fx + pArity (fxPred fx) - 1] markCell
          markCont (fxCont fx)
        CExitMinimize cost base _ -> Liveness.visitPattern markWord base cost
        CLabel _ next -> markCont next
        CMinNode _ _ _ _ next -> markCont next
        -- Code is immutable words and cannot be rewritten, so a suspended
        -- stream keeps its activation block contiguous in address order,
        -- while only tracing the slots that remaining instructions at or
        -- after pc can still read. Dead slots are reset to self-references
        -- after drain so their unreachable structures can be collected.
        CStream stream pc base _ _ _ _ next -> markStream stream pc base >> markCont next
      markStream stream pc base = do
        when (base > 0 && base <= top) $ do
          markCell (base - 1)
          modifyIORef' streamBasesRef (IS.insert base)
          Liveness.visitStream markWord base stream pc
      markResults ref = do
        collected <- readIORef ref
        forM_ collected markCopy
      markCopy copy = case copy of
        CpRef a -> markCell a
        CpStruct _ children -> mapM_ markCopy children
        _ -> pure ()
      markAlt alt = case alt of
        AltClauses predicate _ saved _ c -> do
          forM_ [saved .. saved + pArity predicate - 1] markCell
          markCont c
        AltGoals goals base _ _ c -> Liveness.visitGoals markWord base goals >> markCont c
        AltNot _ _ c -> markCont c
        AltIf _ elseGoals c -> do
          forM_ elseGoals (\(goals, base, _, _) -> Liveness.visitGoals markWord base goals)
          markCont c
        AltCount _ _ target base _ c -> Liveness.visitPattern markWord base target >> markCont c
        AltFindAll results _ target base _ c -> Liveness.visitPattern markWord base target >> markResults results >> markCont c
        AltLeaf _ _ c -> markCont c
        AltTable fixRef -> do
          fx <- readIORef fixRef
          forM_ [fxArgs fx .. fxArgs fx + pArity (fxPred fx) - 1] markCell
          markCont (fxCont fx)
        AltAnswers _ saved arity c -> forM_ [saved .. saved + arity - 1] markCell >> markCont c
        AltRetract _ _ saved c -> markCell saved >> markCont c
        AltBetween _ _ saved c -> markCell saved >> markCont c
        AltMinimize ref _ c -> do
          mn <- readIORef ref
          forM_ (mnBest mn) $ \(_, bound, _, _, _, watched, savedAttrs) -> do
            forM_ bound $ \(addr, copy) -> markCell addr >> markCopy copy
            forM_ savedAttrs $ \(kc, mc) -> markCopy kc >> mapM_ markCopy mc
            markWatched watched
          markCont c
        AltLabel _ _ _ c -> markCont c
        AltOptimize _ _ _ _ _ c -> markCont c
        AltNative predicate _ saved _ _ _ c -> forM_ [saved .. saved + pArity predicate - 1] markCell >> markCont c
        AltDynFacts _ _ saved arity c -> forM_ [saved .. saved + arity - 1] markCell >> markCont c
      -- Constraint stores retain logical variables independently of the
      -- suspended syntax. Their watched cells, and pending reconciliation
      -- cells, must survive even when a local has no remaining goal use.
      markWatched watched = forM_ (IS.toList watched) $ \addr ->
        when (addr >= 0 && addr < top) (markCell addr)
      markAttrs attrs = forM_ (IM.toList attrs) $ \(addr, mods) ->
        when (addr >= 0 && addr < top) (markCell addr >> mapM_ markWord mods)
  -- The query block is a root even when no continuation names it any
  -- more: the answer is exported from it.
  forM_ [0 .. queryCells - 1] markCell
  forM_ [0 .. nargs - 1] $ \i -> readArg s i >>= markWord
  markCont cont
  readIORef (mWatched m) >>= markWatched
  readIORef (mAttrs m) >>= markAttrs
  pendingCount0 <- readReg s rBOUND
  when (pendingCount0 > 0) $ do
    pending <- boundPtr s
    forM_ [0 .. pendingCount0 - 1] $ \i -> do
      addr <- peekAt pending i
      when (addr >= 0 && addr < top) (markCell addr)
  choiceTop <- choiceTop m
  forM_ [0 .. choiceTop - 1] $ \i -> do
    choice <- readChoice m i
    markAlt (chAlt choice)
    markWatched (chWatched choice)
    markAttrs (chAttrs choice)
  drain
  streamBases <- readIORef streamBasesRef
  forM_ (IS.toList streamBases) $ \base -> do
    marker <- peekAt arr (base - 1)
    forM_ [base .. min (top - 1) (base - 1 + markerVars marker)] $ \a -> do
      live <- unsafeRead marks a
      unless live $ do
        pokeAt arr a (refWord a)
        unsafeWrite marks a True
  -- Forwarding: fwd a = live cells below a.
  let fwd = gcForward workspace
  let count !a !n
        | a > top = pure ()
        | otherwise = do
            unsafeWrite fwd a n
            live <- if a < top then unsafeRead marks a else pure False
            count (a + 1) (if live then n + 1 else n)
  count 0 0
  newTop <- unsafeRead fwd top
  -- Entries from abandoned branches may point above the heap top.
  let liveCell addr = if addr < top then unsafeRead marks addr else pure False
      forward a = unsafeRead fwd a
      reloc w
        | tagOf w == tagRef = refWord <$> forward (valOf w)
        | tagOf w == tagStr = strWord <$> forward (valOf w)
        | otherwise = pure w
      slide !a
        | a >= top = pure ()
        | otherwise = do
            live <- unsafeRead marks a
            when live $ do
              w <- peekAt arr a
              w' <- reloc w
              a' <- forward a
              pokeAt arr a' w'
            slide (a + 1)
  -- Trail: keep entries of live cells, remember how many survive below
  -- each original index for the choice points' marks.
  trailArr <- trailPtr s
  let keptBelow = gcTrailForward workspace
  -- Parse backwards because an old-value word has no entry tag. Record
  -- entry widths in the forwarding array, then compact forwards, replacing
  -- each width with its prefix count. No boxed list of trail entries is
  -- needed, and destinations never overwrite an unread source entry.
  let classify !i
        | i < 0 = pure ()
        | otherwise = do
            entry <- peekAt trailArr i
            let len = if odd entry then 2 else 1
            unsafeWrite keptBelow (i + 1 - len) len
            classify (i - len)
      compactTrail !start !k
        | start >= trailLen = pure k
        | otherwise = do
            len <- unsafeRead keptBelow start
            entry <- peekAt trailArr (start + len - 1)
            old <- if len == 2 then peekAt trailArr start else pure 0
            unsafeWrite keptBelow start k
            when (len == 2) (unsafeWrite keptBelow (start + 1) k)
            let !addr = entry `div` 2
            live <- liveCell addr
            stillBound <-
              if live && len == 1
                then do
                  w <- peekAt arr addr
                  pure (w /= refWord addr)
                else pure live
            if stillBound
              then do
                addr' <- forward addr
                if len == 1
                  then pokeAt trailArr k (addr' * 2)
                  else do
                    pokeAt trailArr k old
                    pokeAt trailArr (k + 1) (addr' * 2 + 1)
                compactTrail (start + len) (k + len)
              else compactTrail (start + len) k
  classify (trailLen - 1)
  keptTotal <- compactTrail 0 0
  unsafeWrite keptBelow trailLen keptTotal
  setTrailTop s keptTotal
  -- Suspended syntax now captures only the cells it actually uses. Slot
  -- references become PWord values before the activation markers vanish;
  -- the shared predicate/clause plans remain unchanged.
  let relocCont c = case c of
        CDone -> pure CDone
        CGoals goals base barrier depth next ->
          (\gs -> CGoals gs 0 barrier depth) <$> Liveness.relocateGoals reloc base goals <*> relocCont next
        CReturn commit guard check d next -> do
          check' <- case check of
            Nothing -> pure Nothing
            Just (key, sig, ws) -> Just . (,,) key sig <$> mapM reloc ws
          CReturn commit guard check' d <$> relocCont next
        CExitIf sentinel thenGoals base barrier depth next ->
          (\gs -> CExitIf sentinel gs 0 barrier depth) <$> Liveness.relocateGoals reloc base thenGoals <*> relocCont next
        CExitNot sentinel flag depth -> pure (CExitNot sentinel flag depth)
        CExitCount results depth -> pure (CExitCount results depth)
        -- Shared buffers are relocated once, through the sentinel's alternative.
        CExitFindAll sentinel results template base entryHeap depth ->
          (\p h -> CExitFindAll sentinel results p 0 h depth) <$> Liveness.relocatePattern reloc base template <*> forward entryHeap
        CExitTable fixRef -> pure (CExitTable fixRef)
        CLabel variables next -> CLabel variables <$> relocCont next
        CMinNode select cost variables ref next -> CMinNode select cost variables ref <$> relocCont next
        CExitMinimize cost base ref -> (\p -> CExitMinimize p 0 ref) <$> Liveness.relocatePattern reloc base cost
        -- The code names slots by offset, so the block must not be detached:
        -- forward the base and keep it.
        CStream stream pc base barrier depth commitHeight guardBase next ->
          CStream stream pc <$> forward base <*> pure barrier <*> pure depth <*> pure commitHeight <*> pure guardBase <*> relocCont next
      relocResults ref = do
        collected <- readIORef ref
        relocated <- forM collected relocCopy
        writeIORef ref relocated
      relocCopy copy = case copy of
        CpRef a -> CpRef <$> forward a
        CpStruct f children -> CpStruct f <$> mapM relocCopy children
        other -> pure other
      relocAlt alt = case alt of
        AltClauses predicate more saved depth c ->
          AltClauses predicate more <$> forward saved <*> pure depth <*> relocCont c
        AltGoals goals base barrier depth c ->
          (\gs -> AltGoals gs 0 barrier depth) <$> Liveness.relocateGoals reloc base goals <*> relocCont c
        AltNot flag buffer c -> AltNot flag buffer <$> relocCont c
        AltIf counter elseGoals c -> do
          elseGoals' <- case elseGoals of
            Nothing -> pure Nothing
            Just (goals, base, barrier, depth) -> do
              goals' <- Liveness.relocateGoals reloc base goals
              pure (Just (goals', 0, barrier, depth))
          AltIf counter elseGoals' <$> relocCont c
        AltCount results buffer target base depth c ->
          (\p -> AltCount results buffer p 0 depth) <$> Liveness.relocatePattern reloc base target <*> relocCont c
        AltFindAll results buffer target base depth c -> do
          relocResults results
          (\p -> AltFindAll results buffer p 0 depth) <$> Liveness.relocatePattern reloc base target <*> relocCont c
        AltLeaf items previous c -> AltLeaf items previous <$> relocCont c
        AltTable fixRef -> do
          fx <- readIORef fixRef
          saved' <- forward (fxArgs fx)
          c' <- relocCont (fxCont fx)
          writeIORef fixRef fx {fxArgs = saved', fxCont = c'}
          pure (AltTable fixRef)
        AltAnswers answers saved arity c ->
          AltAnswers answers <$> forward saved <*> pure arity <*> relocCont c
        AltRetract facts key saved c ->
          AltRetract facts key <$> forward saved <*> relocCont c
        AltBetween value hi saved c -> AltBetween value hi <$> forward saved <*> relocCont c
        AltMinimize ref buffer c -> do
          mn <- readIORef ref
          best' <- case mnBest mn of
            Nothing -> pure Nothing
            Just (n, bound, tables, dynamic, store, watched, savedAttrs) -> do
              bound' <- forM bound $ \(addr, copy) -> (,) <$> forward addr <*> relocCopy copy
              savedAttrs' <- forM savedAttrs $ \(kc, mc) -> (,) <$> relocCopy kc <*> traverse relocCopy mc
              watchedList <- forM (IS.toList watched) $ \addr -> do
                keep <- liveCell addr
                if keep then (: []) <$> forward addr else pure []
              pure (Just (n, bound', tables, dynamic, store, IS.fromList (concat watchedList), savedAttrs'))
          entryHeap' <- forward (mnEntryHeap mn)
          entryTrail' <- unsafeRead keptBelow (mnEntryTrail mn)
          writeIORef ref mn {mnEntryHeap = entryHeap', mnEntryTrail = entryTrail', mnBest = best'}
          AltMinimize ref buffer <$> relocCont c
        AltLabel variables selected values c -> AltLabel variables selected values <$> relocCont c
        AltOptimize variables selected value goal minimum c -> AltOptimize variables selected value goal minimum <$> relocCont c
        AltNative predicate kernel saved entryH entryTR d c ->
          AltNative predicate kernel <$> forward saved <*> forward entryH <*> unsafeRead keptBelow entryTR <*> pure d <*> relocCont c
        AltDynFacts key factsSeq saved arity c ->
          AltDynFacts key factsSeq <$> forward saved <*> pure arity <*> relocCont c
      relocAttrs attrs =
        if IM.null attrs
          then pure IM.empty
          else do
            pairs <- forM (IM.toList attrs) $ \(addr, mods) -> do
              keep <- liveCell addr
              if keep
                then do
                  addr' <- forward addr
                  mods' <- traverse reloc mods
                  pure [(addr', mods')]
                else pure []
            pure (IM.fromList (concat pairs))
  cont' <- relocCont cont
  forM_ [0 .. nargs - 1] $ \i -> readArg s i >>= reloc >>= writeArg s i
  varCells <- readIORef (mVarCells m)
  live <- forM (IM.toList varCells) $ \(ident, addr) -> do
    keep <- liveCell addr
    if keep then (\a -> [(ident, a)]) <$> forward addr else pure []
  writeIORef (mVarCells m) (IM.fromList (concat live))
  watched <- readIORef (mWatched m)
  watched' <- forM (IS.toList watched) $ \addr -> do
    keep <- liveCell addr
    if keep then (: []) <$> forward addr else pure []
  writeIORef (mWatched m) (IS.fromList (concat watched'))
  readIORef (mAttrs m) >>= relocAttrs >>= writeIORef (mAttrs m)
  pendingCount <- readReg s rBOUND
  when (pendingCount > 0) $ do
    pendingAddrs <- drainBound s
    forM_ pendingAddrs $ \addr -> do
      keep <- liveCell addr
      when keep (forward addr >>= recordBoundCell s)
  forM_ [0 .. choiceTop - 1] $ \i -> do
    choice <- readChoice m i
    h' <- forward (chH choice)
    tr' <- unsafeRead keptBelow (chTR choice)
    alt' <- relocAlt (chAlt choice)
    watchedList <- forM (IS.toList (chWatched choice)) $ \addr -> do
      keep <- liveCell addr
      if keep then (: []) <$> forward addr else pure []
    attrs' <- relocAttrs (chAttrs choice)
    writeChoice m i choice {chH = h', chTR = tr', chAlt = alt', chWatched = IS.fromList (concat watchedList), chAttrs = attrs'}
  -- Names move with their surviving cells; sliding keeps address order.
  knownIds <- readIORef (logicalIds s)
  retainedIds <- fmap concat . forM (IM.toAscList knownIds) $ \(addr, v) -> do
    keep <- liveCell addr
    if keep then (\addr' -> [(addr', v)]) <$> forward addr else pure []
  replaceLogicalIds s newTop (IM.fromDistinctAscList retainedIds)
  slide 0
  setHeapTop s newTop
  recordCollection s top newTop
  refreshHb m
  when traceOn (checkInvariants m cont')
  floor' <- readReg s rGCLIM
  writeReg s rGCLIM (max (min floor' initialCollectLimit) (newTop * 4))
  pure cont'
