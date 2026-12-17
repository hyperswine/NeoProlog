{-# LANGUAGE BangPatterns #-}

-- | Compile an inferred 'P.Program' and a query into the core's plans.
--
-- Clause heads become argument patterns matched against call words without
-- building a head term. Bodies become goal plans over activation slots. The
-- compiler also decides, once per program, whether every reachable construct
-- is inside the core's supported subset; otherwise the caller keeps using the
-- existing machine.
module Infera.Core.Compile
  ( Pattern (..),
    Expr (..),
    Plan (..),
    exprPlan,
    planMiss,
    planApply,
    ArithOp (..),
    CmpOp (..),
    Check (..),
    Goal (..),
    Trust (..),
    Pred (..),
    PredRef,
    Clause (..),
    ArgIndex (..),
    DecisionIndex (..),
    DecisionTree (..),
    Candidates (..),
    candidateList,
    Key (..),
    ClauseStream (..),
    StreamRef (..),
    CoreProgram (..),
    ProgramScope,
    scopeSymbols,
    scopeImage,
    ProgramImage,
    Unsupported (..),
    programScope,
    compileProgram,
    compileQueryGoals,
    compileGoalTerm,
    plainUserCall,
    candidateClauses,
    lookupFact2,
    keyOfWord,
  )
where

import Control.Monad (forM, forM_)
import Data.Array (Array, listArray)
import qualified Data.Array.IArray as IA
import Data.Array.Base (numElements, unsafeAt, unsafeFreeze, unsafeRead, unsafeWrite)
import Data.Array.IO (IOUArray, newArray)
import Data.Array.Unboxed (UArray)
import Data.Bits (shiftR, (.&.))
import Control.Concurrent.MVar (MVar, modifyMVar, newMVar, withMVar)
import Data.IORef
import Data.List (nub, stripPrefix)
import Data.Maybe (fromMaybe, isJust, isNothing)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as Map
import Foreign.Ptr (Ptr)
import Infera.Core.Jit (JitKernel, compileJitKernel)
import Infera.Core.Ops
import Infera.Core.Store
import Infera.Error (PredKey, SolveError (..))
import System.IO.Unsafe (unsafePerformIO)
import Infera.Infer (joinSort)
import qualified Infera.Program as P
import Infera.AttributeSupport (attributeNames)
import Infera.Standard (standardModule)
import qualified Infera.Syntax as S
import Infera.Syntax (Term (..))
import System.Mem.StableName (StableName, makeStableName)

-- | How a goal argument or head argument is obtained or matched.
data Pattern
  = -- | activation variable, offset from the activation base
    PSlot !Int
  | -- | first occurrence of an activation variable in a clause head: the
    -- cell is still unbound and unreferenced, so matching is a plain write
    PFirst !Int
  | -- | a ready word: a constant, or a runtime cell handed to a dynamic goal
    PWord !Word'
  | -- | functor word and argument patterns
    PStruct !Word' [Pattern]
  | -- | arithmetic structure in a call argument: evaluated when ground,
    -- otherwise built as data (the reference normalises call arguments)
    PArith !Word' !ArithOp [Pattern]

data ArithOp = OpPlus | OpMinus | OpMul | OpDiv | OpMod | OpPow | OpNeg | OpAbs | OpMin | OpMax
  deriving (Eq, Show)

data Expr
  = EImm !Int
  | EBig !Integer
  | EFlt !Double
  | -- | evaluate a word at runtime: a number, or arithmetic data
    EPat Pattern
  | EOp !ArithOp [Expr]

-- | A compiled plan for a common arithmetic shape: a slot or immediate, or
-- one binary operator over two of them with at least one slot. It runs
-- directly on immediate integer words, under the same bounds as the
-- general fast path, and misses on any other operand or result; the
-- general evaluator then decides the outcome. 'PlanNone' marks every other
-- shape. Plans are derived from their 'Expr' by 'exprPlan', so anything
-- that rewrites an expression rebuilds its plan the same way.
data Plan
  = PlanNone
  | PlanImm !Int
  | PlanSlot !Int
  | -- | slot op immediate
    PlanSI !ArithOp !Int !Int
  | -- | immediate op slot
    PlanIS !ArithOp !Int !Int
  | -- | slot op slot
    PlanSS !ArithOp !Int !Int

exprPlan :: Expr -> Plan
exprPlan expr = case expr of
  EImm n -> PlanImm n
  EPat p | Just v <- slotOf p -> PlanSlot v
  EOp op [a, b] | planOp op -> case (a, b) of
    (EPat pa, EImm k) | Just v <- slotOf pa -> PlanSI op v k
    (EImm k, EPat pb) | Just v <- slotOf pb -> PlanIS op k v
    (EPat pa, EPat pb) | Just v <- slotOf pa, Just w <- slotOf pb -> PlanSS op v w
    _ -> PlanNone
  _ -> PlanNone
  where
    slotOf (PSlot v) = Just v
    slotOf (PFirst v) = Just v
    slotOf _ = Nothing
    planOp op = op `elem` [OpPlus, OpMinus, OpMul, OpDiv, OpMod, OpMin, OpMax]

data CmpOp = CmpGt | CmpLt | CmpGte | CmpLte deriving (Eq, Show)

data Check = CkVar | CkNonvar | CkGround | CkInt | CkFloat | CkNum | CkStr | CkAtom | CkChar | CkList
  deriving (Eq, Show)

-- | Predicates are resolved through a reference so that bodies can name
-- predicates compiled later (or recursively) without a runtime map lookup.
type PredRef = IORef Pred

-- | What a call site has proven about a callee's declared contract: the
-- signature alternative the runtime may select without testing groundness,
-- and per argument whether the entry sort check may be skipped.
data Trust = Trust !Int [Bool]

data Goal
  = GCall !PredRef [Pattern] !(Maybe Trust)
  | -- | a call to a tabled predicate
    GTabled !PredRef [Pattern]
  | -- | a call to a dynamic name without clauses: its asserted facts
    GCallFacts !PredKey [Pattern]
  | GAssert Pattern
  | GRetract Pattern
  | GRetractAll Pattern
  | -- | @minimize Cost Goal@
    GMinimize Pattern [Goal]
  | -- | a variable goal (True) or @call/N@ (False): a goal word plus extra arguments
    GCallDyn !Bool Pattern [Pattern]
  | GAnd [Goal]
  | GUnify Pattern Pattern
  | GEquiv Pattern Pattern
  | -- | disequality; a constraint when non-ground, which the core abandons
    GNeq Pattern Pattern
  | -- | the expression's 'exprPlan' is kept beside it
    GIs Pattern Expr !Plan
  | GCmp !CmpOp Expr Expr !Plan !Plan
  | GTrue
  | GFail
  | GCut
  | GOr [Goal] [Goal]
  | GIf [Goal] [Goal] (Maybe [Goal])
  | GNot [Goal]
  | GOnce [Goal]
  | GFindAll Pattern [Goal] Pattern
  | -- | Verified findall/length fusion; original goals cover unusual targets.
    GCount [Goal] Pattern [Goal]
  | -- | Verified std AVL operation (put/get), arguments and original body.
    GAssoc !Bool [Pattern] [Goal]
  | GCheck !Check Pattern
  | -- | write (False) or writeln (True)
    GWrite !Bool Pattern
  | GNl
  | GError SolveError
  | -- | a leaf builtin evaluated by the reference implementation on
    -- exported terms, with its bindings imported back
    GLeaf !String [Pattern]
  | -- | @phrase NT L@
    GPhrase Pattern Pattern
  | -- | @phrase_from_file NT Path@
    GPhraseFile Pattern Pattern
  | -- | @emit NT@
    GEmit Pattern
  | -- | runtime only: write the character list in a slot
    GEmitText Pattern
  | -- | a construct outside the core: abandon the run and fall back
    GUnsupported Term

-- | One side-table entry of a clause stream: the values an instruction
-- cannot carry as an unboxed word. Calls need the callee and the contract
-- evidence of the call site, an escape needs the goals that stay on the tree
-- interpreter, and a structure that meets an unbound argument needs the
-- slots it must occurs-check once it is built in write mode.
data StreamRef
  = SRefCall !PredRef !(Maybe Trust)
  | SRefEscape ![Goal]
  | -- | the slots a structure built in write mode must occurs-check: the
    -- repeated variables inside it. A first occurrence is a fresh variable and
    -- a constant holds no variable, so neither can contain the target.
    SRefOccurs ![Int]

-- | A clause as a flat instruction stream over unboxed words, with the side
-- table of boxed values its instructions index. See
-- [Ops](../src/Infera/Core/Ops.hs) for the encoding.
data ClauseStream = ClauseStream
  { csCode :: !(UArray Int Int),
    csRefs :: !(Array Int StreamRef)
  }

data Clause = Clause
  { clVars :: !Int,
    -- | Slots not initialized by a first head occurrence. Head construction
    -- initializes its first occurrences in the same left-to-right order as
    -- matching, so allocation need not clear those cells beforehand.
    clInitSlots :: [Int],
    clHead :: [Pattern],
    clBody :: [Goal],
    -- | the clause's result provably satisfies every declared alternative,
    -- so its return check may be skipped
    clTrustReturn :: !Bool,
    -- | the clause as an instruction stream, absent when a head argument is
    -- outside the encodable fragment
    clStream :: !(Maybe ClauseStream)
  }

data Key = KAtm !Int | KInt !Int | KChr !Int | KFun !Word' | KBig !Integer | KFlt !Double | KStr !String
  deriving (Eq, Ord, Show)

-- | Selected clause ordinals, ascending. Every index result is built once
-- at compile time, and a singleton is the predicate's shared value for that
-- ordinal, so a call that only looks results up allocates nothing.
data Candidates
  = NoCandidate
  | OneCandidate !Int
  | -- | two or more
    Candidates !(UArray Int Int)

candidateList :: Candidates -> [Int]
candidateList NoCandidate = []
candidateList (OneCandidate i) = [i]
candidateList (Candidates xs) = [unsafeAt xs k | k <- [0 .. numElements xs - 1]]

-- | Per-position clause selection: immediate keys (atom, integer, character
-- and functor words) map to the ascending candidates sharing that key or
-- open at the position; boxed keys go through a value map; an unbound or
-- unknown key yields the open clauses.
data ArgIndex = ArgIndex
  { aiFast :: !(IM.IntMap Candidates),
    aiBoxed :: !(Map.Map Key Candidates),
    aiOpen :: !Candidates,
    -- | some clause has a key at this position
    aiSelective :: !Bool,
    -- | an immediate key that keeps every clause (the cons of a list
    -- predicate whose clauses all take a cons there), so meeting it needs no
    -- lookup; 'minBound' when there is none, which no key word equals
    aiAll :: !Int
  }

-- | A bounded, compiled discriminator below an argument's principal
-- functor. Every ancestor is checked before reading a child cell; open
-- head variables remain candidates at every descendant position.
data DecisionIndex = DecisionIndex !Int [Int] !ArgIndex

-- Only a leading comparison between immediate integers (or compatibility of
-- repeated head variables) can reject a clause here. Unknown values remain
-- on the ordinary execution path, including its instantiation and type errors.
-- | An operand of a selection guard: an integer literal, an argument
-- register (or a sub-term of one at a short path), or an arithmetic
-- operation over operands, evaluated like the interpreter's plans.
data GuardValue = GuardInt !Int | GuardArg !Int [Int] | GuardOp !ArithOp GuardValue GuardValue

data GuardRel = RelGt | RelLt | RelGte | RelLte | RelEq | RelNe deriving (Eq, Show)

-- | A clause's leading test, decidable from the argument registers alone:
-- the clause is skipped when the test fails, and tried as usual when it
-- cannot be decided.
data IntGuard
  = IntGuard !GuardRel !GuardValue !GuardValue
  | -- | Repeated head variable at two paths: can only match when the two
    -- positions are unifiable (same tag and key when both are bound).
    GuardSameTerm !Int [Int] !Int [Int]
  | -- | Leading structural disequality (@!=@ or @not (A == B)@) between two
    -- head paths: fails when both are identical immediate constants.
    GuardDiffTerm !Int [Int] !Int [Int]
  | -- | Leading type check (@is_int@, @is_atom@, @is_char@) on a head path:
    -- fails when the argument is bound to a non-boxed value with a different tag.
    GuardTag !Int [Int] !Int

-- | Load-time compiled single-pass decision tree for pure clause selection.
data DecisionTree
  = DTLeaf !Candidates
  | DTSwitchArg !Int !Int !(IM.IntMap DecisionTree) !(Map.Map Key DecisionTree) !DecisionTree !DecisionTree
  | DTGroupArg !Int !DecisionTree !DecisionTree
  | DTSwitchPath !Int [Int] !Int !(IM.IntMap DecisionTree) !(Map.Map Key DecisionTree) !DecisionTree !DecisionTree
  | DTGuard !IntGuard !DecisionTree !DecisionTree
  | DTFallback

data Pred = Pred
  { pKey :: !PredKey,
    pArity :: !Int,
    pClauses :: !(Array Int Clause),
    pClauseCount :: !Int,
    pIndex :: [ArgIndex],
    -- | the selective principal indexes with their argument positions; a
    -- non-selective index never narrows a selection, so it is not visited
    pPrincipal :: [(Int, ArgIndex)],
    pDecisions :: [DecisionIndex],
    -- | the same decisions grouped by argument position: an unbound argument
    -- skips every path below it with one check
    pDecisionGroups :: [(Int, [DecisionIndex])],
    -- | the leading immediate-integer guard of each clause, if any
    pIntGuards :: !(Array Int (Maybe IntGuard)),
    pHasGuards :: !Bool,
    -- | compiled single-pass decision tree for pure calls
    pDecisionTree :: !DecisionTree,
    -- | every clause, and each ordinal alone
    pAll :: !Candidates,
    pOne :: !(Array Int Candidates),
    pIndexed :: !Bool,
    pDecls :: [P.Signature],
    pInferred :: !P.Signature,
    -- | argument positions whose ground arithmetic is evaluated before the
    -- call ('P.evalArgPositions'); arithmetic elsewhere is data
    pEvalArgs :: [Int],
    -- | inferred semidet: the argument positions that must be ground for
    -- the call to commit after its first solution
    pSwitch :: !(Maybe [Int]),
    -- | every clause's return is trusted: calls push no return check
    pTrustReturn :: !Bool,
    pJit :: !(Maybe JitKernel),
    -- | Open-addressed unboxed (key0, val1) hash table for 2-argument
    -- immediate ground fact tables with distinct first-argument keys.
    pFact2 :: !(Maybe (UArray Int Int))
  }

data CoreProgram = CoreProgram
  { cpPreds :: Map.Map PredKey PredRef,
    cpQuery :: [Goal],
    cpQueryVars :: !Int,
    cpNil :: !Word',
    cpCons :: !Word',
    -- | arithmetic functor words and their operators
    cpArith :: IM.IntMap ArithOp,
    -- | the first construct that would make a run fall back, if any
    cpUnsupported :: Maybe String
  }

newtype Unsupported = Unsupported String deriving (Show)

data Ctx = Ctx
  { -- | the program's intern tables: atoms, functors and boxed constants.
    -- Compilation never touches a live store, so a compiled image is
    -- independent of the query that happens to be running.
    ctxSymbols :: Symbols,
    ctxProgram :: P.Program,
    ctxPreds :: Map.Map PredKey PredRef,
    -- | compiling a goal handed to call/N at runtime: nothing is recorded
    ctxDynamic :: Bool,
    ctxFolds :: Maybe (MVar (Map.Map String PredRef)),
    ctxProblems :: IORef [String],
    -- | slots proven ground, with their sort, at this point of the clause
    ctxFacts :: IORef (IM.IntMap S.Sort),
    -- | slots that may already be bound at this point of the clause
    ctxSeen :: IORef IS.IntSet,
    ctxCons :: Word',
    ctxNil :: Word'
  }

-- | Is every term of sort @a@ also of sort @b@?
subSort :: S.Sort -> S.Sort -> Bool
subSort a b = joinSort a b == b

-- | Everything a program contributes to a run: the compiled predicates, the
-- words compilation baked (atoms, functors and boxed constants) and the first
-- construct that would make a run fall back. It depends only on the program
-- and on its intern tables, never on the query, so it is built once at load
-- and shared by every query against that program.
data ProgramImage = ProgramImage
  { piPreds :: Map.Map PredKey PredRef,
    piFolds :: MVar (Map.Map String PredRef),
    piNil :: !Word',
    piCons :: !Word',
    piArith :: !(IM.IntMap ArithOp),
    piUnsupported :: Maybe String
  }

-- | A program's intern tables and its compiled image, memoized on program
-- identity. Holding the program in the entry is what makes identity a sound
-- key: the value cannot be collected and its address reused while the entry
-- refers to it, so a stale hit cannot be forged.
data ProgramScope = ProgramScope
  { scopeName :: StableName P.Program,
    scopeProgram :: P.Program,
    scopeSymbols :: Symbols,
    scopeImage :: ProgramImage
  }

{-# NOINLINE scopeCache #-}
scopeCache :: IORef (Maybe ProgramScope)
scopeCache = unsafePerformIO (newIORef Nothing)

scopeLock :: MVar ()
scopeLock = unsafePerformIO (newMVar ())
{-# NOINLINE scopeLock #-}

-- | The intern tables and compiled image of a program, compiling it on first
-- use. A query against the same loaded program reuses both; a reloaded or
-- edited program is a different value and compiles again.
programScope :: P.Program -> IO ProgramScope
programScope program = do
  name <- makeStableName program
  cached <- readIORef scopeCache
  case cached of
    Just scope | scopeName scope == name -> pure scope
    _ -> withMVar scopeLock $ \() -> do
      cached' <- readIORef scopeCache
      case cached' of
        Just scope | scopeName scope == name -> pure scope
        _ -> do
          syms <- newSymbols
          image <- compileImage syms program
          let scope = ProgramScope name program syms image
          writeIORef scopeCache (Just scope)
          pure scope

compileImage :: Symbols -> P.Program -> IO ProgramImage
compileImage syms program = do
  let preds =
        P.programPreds program
          ++ [ P.defaultLengthPred
               | isNothing (P.lookupPred ("length", 2) program)
                   && not (P.nameHasFlag program "length" S.FlagDynamic)
             ]
  problems <- newIORef []
  nilW <- atmWord <$> internAtom syms "nil"
  consW <- (\f -> funWord f 2) <$> internFunctor syms "cons" 2
  refs <- forM preds $ \p -> do
    ref <- newIORef (error "predicate compiled later")
    pure (P.predKey p, ref)
  facts <- newIORef IM.empty
  seen <- newIORef IS.empty
  folds <- newMVar Map.empty
  let table = Map.fromList refs
      ctx = Ctx syms program table False (Just folds) problems facts seen consW nilW
  forM_ preds $ \p -> do
    compiled <- compilePred ctx p
    writeIORef (table Map.! P.predKey p) compiled
  arith <- forM arithFunctors $ \(name, arity, op) -> do
    fid <- internFunctor syms name arity
    pure (funWord fid arity, op)
  found <- reverse <$> readIORef problems
  pure
    ProgramImage
      { piPreds = table,
        piFolds = folds,
        piNil = nilW,
        piCons = consW,
        piArith = IM.fromList arith,
        piUnsupported = case found of
          (problem : _) -> Just problem
          [] -> Nothing
      }

-- | The query half of compilation: its goals, against the shared image.
compileQueryGoals :: ProgramScope -> S.Query -> IO (Maybe String, [Goal])
compileQueryGoals scope query = do
  let image = scopeImage scope
  problems <- newIORef []
  facts <- newIORef IM.empty
  seen <- newIORef IS.empty
  let ctx =
        Ctx (scopeSymbols scope) (scopeProgram scope) (piPreds image) False (Just (piFolds image)) problems
          facts seen (piCons image) (piNil image)
  goals <- compileBody ctx (S.queryGoals query)
  found <- reverse <$> readIORef problems
  pure (firstOf found, goals)
  where
    firstOf (problem : _) = Just problem
    firstOf [] = Nothing

-- | Compile a query against a program's shared image. Constructs outside the
-- core compile to runtime abandonment; the first one met - a program's before
-- a query's - is recorded in 'cpUnsupported' for diagnostics.
compileProgram :: ProgramScope -> S.Query -> IO (Either Unsupported CoreProgram)
compileProgram scope query = do
  (problem, goals) <- compileQueryGoals scope query
  let image = scopeImage scope
  pure
    ( Right
        CoreProgram
          { cpPreds = piPreds image,
            cpQuery = goals,
            cpQueryVars = S.queryNVars query,
            cpNil = piNil image,
            cpCons = piCons image,
            cpArith = piArith image,
            cpUnsupported = case piUnsupported image of
              first@(Just _) -> first
              Nothing -> problem
          }
    )

compilePred :: Ctx -> P.Pred -> IO Pred
compilePred ctx p = do
  let clauses = IM.elems (P.predClauses p)
      arity = snd (P.predKey p)
      isUnreferencedDefaultLength =
        P.predKey p == ("length", 2)
          && isNothing (P.lookupPred ("length", 2) (ctxProgram ctx))
          && not
            ( any
                (hasLengthCall . S.clauseBody)
                [cl | pr <- P.programPreds (ctxProgram ctx), cl <- IM.elems (P.predClauses pr)]
            )
      hasLengthCall = any termMentionsLength
      termMentionsLength (S.Compound "length" [_, _]) = True
      termMentionsLength (S.Compound _ as) = any termMentionsLength as
      termMentionsLength _ = False
  compiledClauses <- mapM (compileClause ctx (P.predDecls p)) clauses
  jitKernel <-
    if isUnreferencedDefaultLength
      then pure Nothing
      else
        compileJitKernel
          (ctxSymbols ctx)
          coreBuiltinGoal
          (ctxNil ctx)
          (ctxCons ctx)
          (ctxProgram ctx)
          (P.predKey p)
          (P.predDecls p)
          (P.predInferred p)
          clauses
  let count = length compiledClauses
  let ones = listArray (0, max 0 (count - 1)) (map OneCandidate [0 .. count - 1])
      shared = toCandidates ones
  index <- mapM (\i -> buildIndex (ctxSymbols ctx) shared i compiledClauses) [0 .. arity - 1]
  let paths = take (if count > 1 then 32 else 0) . nub $
        [(i, path) | clause <- compiledClauses, (i, pattern) <- zip [0 ..] (clHead clause),
          path <- nestedPaths 3 pattern]
  decisions <- forM paths $ \(i, path) -> do
    decision <- buildIndexAt (ctxSymbols ctx) shared i path compiledClauses
    pure (DecisionIndex i path decision)
  let guards = map leadingIntGuard compiledClauses
      principal = [(i, idx) | (i, idx) <- zip [0 ..] index, aiSelective idx]
      selDecisions = [decision | decision@(DecisionIndex _ _ idx) <- decisions, aiSelective idx]
      decisionGroups' =
        [ (i, group)
          | i <- [0 .. arity - 1],
            let group = [decision | decision@(DecisionIndex j _ idx) <- decisions, j == i, aiSelective idx],
            not (null group)
        ]
      hasGuards = any isJust guards
      indexed =
        P.predIsIndexed (ctxProgram ctx) p
          && (any aiSelective index || not (null selDecisions) || hasGuards)
      dtree =
        if not indexed || count <= 1
          then DTLeaf (shared [0 .. count - 1])
          else buildPredDecisionTree shared count principal decisionGroups' guards
  fact2 <-
    if arity == 2 && P.predIsIndexed (ctxProgram ctx) p && null (P.predDecls p) && count >= 8
      then buildFact2Table compiledClauses
      else pure Nothing
  pure
    Pred
      { pKey = P.predKey p,
        pArity = arity,
        pClauses = listArray (0, max 0 (count - 1)) compiledClauses,
        pClauseCount = count,
        pIndex = index,
        pPrincipal = principal,
        pDecisions = selDecisions,
        pDecisionGroups = decisionGroups',
        pIntGuards = listArray (0, max 0 (count - 1)) (if null guards then [Nothing] else guards),
        pHasGuards = hasGuards,
        pDecisionTree = dtree,
        pAll = shared [0 .. count - 1],
        pOne = ones,
        pIndexed = indexed,
        pDecls = P.predDecls p,
        pInferred = P.predInferred p,
        pEvalArgs = [i | (i, True) <- zip [0 ..] (P.predEvalArgs p)],
        pSwitch =
          if P.sigDet (P.predInferred p) == S.Semidet
            then Just (filter (< arity) (P.sigSwitch (P.predInferred p)))
            else Nothing,
        pTrustReturn = not (null (P.predDecls p)) && all clTrustReturn compiledClauses,
        pJit = jitKernel,
        pFact2 = fact2
      }

buildFact2Table :: [Clause] -> IO (Maybe (UArray Int Int))
buildFact2Table clauses =
  case mapM extractPair clauses of
    Nothing -> pure Nothing
    Just pairs ->
      let keys = IS.fromList (map fst pairs)
       in if IS.size keys /= length pairs
            then pure Nothing
            else do
              let nextPow2 !c = if c >= 2 * length pairs then c else nextPow2 (c * 2)
                  !cap = nextPow2 16
                  !mask = cap - 1
              arr <- newArray (0, 2 * cap - 1) 0 :: IO (IOUArray Int Int)
              let insertOne :: (Int, Int) -> IO ()
                  insertOne (!k0, !v1) = go ((k0 * 0x9E3779B9) .&. mask)
                    where
                      go :: Int -> IO ()
                      go !s = do
                        cur <- unsafeRead arr (s * 2)
                        if cur == 0
                          then do
                            unsafeWrite arr (s * 2) k0
                            unsafeWrite arr (s * 2 + 1) v1
                          else go ((s + 1) .&. mask)
              mapM_ insertOne pairs
              Just <$> unsafeFreeze arr
  where
    isImm !w = let !t = tagOf w in t == tagInt || t == tagAtm || t == tagChr
    extractPair cl
      | null (clBody cl),
        [PWord w0, PWord w1] <- clHead cl,
        isImm w0 && isImm w1 =
          Just (w0, w1)
      | otherwise = Nothing

lookupFact2 :: UArray Int Int -> Word' -> Word'
lookupFact2 !tbl !k0 =
  let !mask = (numElements tbl `shiftR` 1) - 1
      !s0 = (k0 * 0x9E3779B9) .&. mask
      probe !s =
        let !k = unsafeAt tbl (s * 2)
         in if k == k0
              then unsafeAt tbl (s * 2 + 1)
              else if k == 0 then 0 else probe ((s + 1) .&. mask)
   in probe s0
{-# INLINE lookupFact2 #-}

-- | Build a single-pass 'DecisionTree' when the branching factor is bounded,
-- or 'DTFallback' for predicates with large multi-argument cross products.
buildPredDecisionTree ::
  ([Int] -> Candidates) ->
  Int ->
  [(Int, ArgIndex)] ->
  [(Int, [DecisionIndex])] ->
  [Maybe IntGuard] ->
  DecisionTree
buildPredDecisionTree shared count principal groups guards
  | length principal == 1 && null groups && not (any isJust guards),
    [(i, idx)] <- principal =
      DTSwitchArg
        i
        (aiAll idx)
        (IM.map DTLeaf (aiFast idx))
        (Map.map DTLeaf (aiBoxed idx))
        (DTLeaf (aiOpen idx))
        (DTLeaf (shared [0 .. count - 1]))
  | count > 32 || length principal > 2 || sum (map (length . snd) groups) > 8 =
      DTFallback
  | otherwise =
      buildPrincipal principal allSet
  where
    allSet = IS.fromDistinctAscList [0 .. count - 1]
    candsToSet NoCandidate = IS.empty
    candsToSet (OneCandidate x) = IS.singleton x
    candsToSet (Candidates xs) = IS.fromDistinctAscList [unsafeAt xs k | k <- [0 .. numElements xs - 1]]
    guardMap = IM.fromList [(i, g) | (i, Just g) <- zip [0 ..] guards]

    buildPrincipal [] s
      | IS.size s <= 1 = DTLeaf (shared (IS.toAscList s))
      | otherwise = buildGroups groups s
    buildPrincipal ((i, idx) : rest) s
      | IS.size s <= 1 = DTLeaf (shared (IS.toAscList s))
      | otherwise =
          let stepCands c =
                let s' = IS.intersection s (candsToSet c)
                 in if IS.size s' <= 1
                      then DTLeaf (shared (IS.toAscList s'))
                      else buildPrincipal rest s'
              missTree = stepCands (aiOpen idx)
              varTree = buildPrincipal rest s
              fastMap = IM.map stepCands (aiFast idx)
              boxedMap = Map.map stepCands (aiBoxed idx)
           in DTSwitchArg i (aiAll idx) fastMap boxedMap missTree varTree

    buildGroups [] s = buildGuards s
    buildGroups ((i, grp) : rest) s
      | IS.size s <= 1 = DTLeaf (shared (IS.toAscList s))
      | otherwise =
          let strTree = buildPaths grp rest s
              nonStrTree = buildGroups rest s
           in DTGroupArg i strTree nonStrTree

    buildPaths [] restGroups s = buildGroups restGroups s
    buildPaths (DecisionIndex i path idx : morePaths) restGroups s
      | IS.size s <= 1 = DTLeaf (shared (IS.toAscList s))
      | otherwise =
          let next s'
                | IS.size s' <= 1 = DTLeaf (shared (IS.toAscList s'))
                | otherwise = buildPaths morePaths restGroups s'
              missTree = next (IS.intersection s (candsToSet (aiOpen idx)))
              varTree = next s
              fastMap = IM.map (next . IS.intersection s . candsToSet) (aiFast idx)
              boxedMap = Map.map (next . IS.intersection s . candsToSet) (aiBoxed idx)
           in DTSwitchPath i path (aiAll idx) fastMap boxedMap missTree varTree

    buildGuards s
      | IS.size s == 0 = DTLeaf NoCandidate
      | otherwise =
          let active = [(ord, g) | ord <- IS.toAscList s, Just g <- [IM.lookup ord guardMap]]
           in if null active
                then DTLeaf (shared (IS.toAscList s))
                else
                  if length active > 5
                    then DTFallback
                    else expandGuards active s

    expandGuards [] s = DTLeaf (shared (IS.toAscList s))
    expandGuards ((ord, g) : rest) s =
      DTGuard g (expandGuards rest s) (expandGuards rest (IS.delete ord s))

-- | Ascending ordinals as a selection result, sharing the singletons.
toCandidates :: Array Int Candidates -> [Int] -> Candidates
toCandidates _ [] = NoCandidate
toCandidates ones [i] = ones `unsafeAt` i
toCandidates _ xs = Candidates (IA.listArray (0, length xs - 1) xs)

buildIndex :: Symbols -> ([Int] -> Candidates) -> Int -> [Clause] -> IO ArgIndex
buildIndex store shared position = buildIndexAt store shared position []

buildIndexAt :: Symbols -> ([Int] -> Candidates) -> Int -> [Int] -> [Clause] -> IO ArgIndex
buildIndexAt syms shared position path clauses = do
  keyed <- forM (zip [0 ..] clauses) $ \(ordinal, clause) -> do
    key <- case patternAtPath (position : path) (clHead clause) of
      Just pattern -> patternKey syms pattern
      Nothing -> pure Nothing
    pure (ordinal :: Int, key)
  let open = IS.fromList [ordinal | (ordinal, Nothing) <- keyed]
      grouped = Map.fromListWith IS.union [(key, IS.singleton ordinal) | (ordinal, Just key) <- keyed]
      withOpen members = shared (IS.toAscList (IS.union members open))
      fast = IM.fromList [(w, withOpen members) | (key, members) <- Map.toList grouped, Just w <- [immediateKey key]]
      boxedKeys = Map.fromList [(key, withOpen members) | (key, members) <- Map.toList grouped, immediateKey key == Nothing]
      everything = [w | (key, members) <- Map.toList grouped, Just w <- [immediateKey key],
                        IS.size (IS.union members open) == length clauses]
  pure (ArgIndex fast boxedKeys (shared (IS.toAscList open)) (not (Map.null grouped)) (case everything of { w : _ -> w; [] -> minBound }))

patternAtPath :: [Int] -> [Pattern] -> Maybe Pattern
patternAtPath [] _ = Nothing
patternAtPath (i : path) patterns = case drop i patterns of
  pattern : _ -> case path of
    [] -> Just pattern
    _ -> case pattern of
      PStruct _ children -> patternAtPath path children
      PArith _ _ children -> patternAtPath path children
      _ -> Nothing
  [] -> Nothing

nestedPaths :: Int -> Pattern -> [[Int]]
nestedPaths depth pattern
  | depth <= 0 = []
  | otherwise = case pattern of
      PStruct _ children -> descend children
      PArith _ _ children -> descend children
      _ -> []
  where
    descend children = concat
      [[ [i] | discriminates child ] ++ map (i :) (nestedPaths (depth - 1) child)
        | (i, child) <- zip [0 ..] children]
    discriminates (PWord _) = True
    discriminates (PStruct _ _) = True
    discriminates (PArith _ _ _) = True
    discriminates _ = False

-- | The guard a clause's leading goals give: a comparison, an @is@ whose
-- target is an integer literal or a head variable, an @is@ into a fresh
-- body variable followed by a test of that variable against an integer
-- literal (@X is I % P, X != 0@), or a leading structural disequality
-- (@!=@ or @not (A == B)@) between two head variables.
leadingIntGuard :: Clause -> Maybe IntGuard
leadingIntGuard clause = case bodyGuard of
  found@(Just _) -> found
  Nothing -> repeatedHeadGuard clause
  where
    bodyGuard = case clBody clause of
      GCmp op a b _ _ : _ -> IntGuard (relOf op) <$> value a <*> value b
      GIs (PWord w) e _ : _ | tagOf w == tagInt -> IntGuard RelEq <$> value e <*> pure (GuardInt (valOf w))
      GIs (PSlot v) e _ : rest
        | Just target <- slotValue v -> IntGuard RelEq target <$> value e
        | otherwise -> case rest of
            GNeq (PSlot v') (PWord w) : _ | v' == v, tagOf w == tagInt -> against RelNe e w
            GNeq (PWord w) (PSlot v') : _ | v' == v, tagOf w == tagInt -> against RelNe e w
            GEquiv (PSlot v') (PWord w) : _ | v' == v, tagOf w == tagInt -> against RelEq e w
            GEquiv (PWord w) (PSlot v') : _ | v' == v, tagOf w == tagInt -> against RelEq e w
            GCmp op (EPat (PSlot v')) (EImm k) _ _ : _ | v' == v -> IntGuard (relOf op) <$> value e <*> pure (GuardInt k)
            GCmp op (EImm k) (EPat (PSlot v')) _ _ : _ | v' == v -> IntGuard (relOf op) (GuardInt k) <$> value e
            _ -> Nothing
      GNeq (PSlot u) (PSlot v) : _ -> diffGuard u v
      GNot [GEquiv (PSlot u) (PSlot v)] : _ -> diffGuard u v
      GCheck CkGround _ : GNot [GEquiv (PSlot u) (PSlot v)] : _ -> diffGuard u v
      GCheck CkGround _ : GNeq (PSlot u) (PSlot v) : _ -> diffGuard u v
      GCheck CkInt (PSlot v) : _ | Just (i, p) <- IM.lookup v slots, length p <= 3 -> Just (GuardTag i p tagInt)
      GCheck CkAtom (PSlot v) : _ | Just (i, p) <- IM.lookup v slots, length p <= 3 -> Just (GuardTag i p tagAtm)
      GCheck CkChar (PSlot v) : _ | Just (i, p) <- IM.lookup v slots, length p <= 3 -> Just (GuardTag i p tagChr)
      _ -> Nothing
    diffGuard u v = do
      (i, p) <- IM.lookup u slots
      (j, q) <- IM.lookup v slots
      if length p <= 3 && length q <= 3
        then Just (GuardDiffTerm i p j q)
        else Nothing
    against rel e w = IntGuard rel <$> value e <*> pure (GuardInt (valOf w))
    relOf op = case op of
      CmpGt -> RelGt
      CmpLt -> RelLt
      CmpGte -> RelGte
      CmpLte -> RelLte
    slots = IM.fromListWith (\_ first -> first)
      [(v, (i, path)) | (i, pattern) <- zip [0 ..] (clHead clause), (v, path) <- slotPaths [] pattern]
    value (EImm n) = Just (GuardInt n)
    value (EPat (PSlot v)) = slotValue v
    value (EPat (PFirst v)) = slotValue v
    value (EOp op [a, b]) | op `elem` [OpPlus, OpMinus, OpMul, OpDiv, OpMod, OpMin, OpMax] = GuardOp op <$> value a <*> value b
    value _ = Nothing
    slotValue v = case IM.lookup v slots of
      Just (i, path) | length path <= 3 -> Just (GuardArg i path)
      _ -> Nothing
    slotPaths path pattern = case pattern of
      PSlot v -> [(v, path)]
      PFirst v -> [(v, path)]
      PStruct _ children -> concat [slotPaths (path ++ [i]) child | (i, child) <- zip [0 ..] children]
      PArith _ _ children -> concat [slotPaths (path ++ [i]) child | (i, child) <- zip [0 ..] children]
      PWord _ -> []

-- | A clause whose head repeats a variable, as in @look K (t K V _ _) V@ or
-- @d X X 1@, can be skipped at selection whenever the two occurrences hold
-- bound values that cannot unify (different tags, different immediate
-- constants, or structures with different functors).
repeatedHeadGuard :: Clause -> Maybe IntGuard
repeatedHeadGuard clause = case repeated of
  ((i, p) : (j, q) : _) : _ -> Just (GuardSameTerm i p j q)
  _ -> Nothing
  where
    occurrences = IM.fromListWith (flip (++))
      [(v, [(i, path)]) | (i, pattern) <- zip [0 ..] (clHead clause), (v, path) <- slots [] pattern, length path <= 3]
    repeated = filter ((> 1) . length) (IM.elems occurrences)
    slots path pattern = case pattern of
      PSlot v -> [(v, path)]
      PFirst v -> [(v, path)]
      PStruct _ children -> concat [slots (path ++ [k]) child | (k, child) <- zip [0 ..] children]
      PArith _ _ children -> concat [slots (path ++ [k]) child | (k, child) <- zip [0 ..] children]
      PWord _ -> []

immediateKey :: Key -> Maybe Int
immediateKey key = case key of
  KAtm i -> Just (atmWord i)
  KInt i -> Just (intWord i)
  KChr i -> Just (chrWord i)
  KFun w -> Just w
  _ -> Nothing

patternKey :: Symbols -> Pattern -> IO (Maybe Key)
patternKey syms pattern = case pattern of
  PSlot _ -> pure Nothing
  PFirst _ -> pure Nothing
  PWord w -> constantKey syms w
  PStruct f _ -> pure (Just (KFun f))
  PArith f _ _ -> pure (Just (KFun f))

-- | The index key of a compiled constant. Compilation only produces atom,
-- immediate, character and boxed words here: no structure cell exists yet.
constantKey :: Symbols -> Word' -> IO (Maybe Key)
constantKey syms w = case tagOf w of
  t | t == tagAtm -> pure (Just (KAtm (valOf w)))
    | t == tagInt -> pure (Just (KInt (valOf w)))
    | t == tagChr -> pure (Just (KChr (valOf w)))
    | t == tagBox -> do
        value <- boxedIn syms w
        pure $ case value of
          BInt n -> Just (KBig n)
          BFlt d | isNaN d -> Nothing
          BFlt d -> Just (KFlt d)
          BStr s -> Just (KStr s)
    | otherwise -> pure Nothing

-- | The index key of a dereferenced word; Nothing for an unbound variable.
keyOfWord :: Store -> Word' -> IO (Maybe Key)
keyOfWord store w = case tagOf w of
  t | t == tagRef -> pure Nothing
    | t == tagAtm -> pure (Just (KAtm (valOf w)))
    | t == tagInt -> pure (Just (KInt (valOf w)))
    | t == tagChr -> pure (Just (KChr (valOf w)))
    | t == tagStr -> Just . KFun . funKey <$> readCell store (valOf w)
    | t == tagBox -> do
        value <- boxed store w
        pure $ case value of
          BInt n -> Just (KBig n)
          BFlt d | isNaN d -> Nothing
          BFlt d -> Just (KFlt d)
          BStr s -> Just (KStr s)
    | otherwise -> pure Nothing

-- ─── the clause stream ───────────────────────────────────────────────────────

-- | Encoding state: instructions and side entries. Instructions are kept in
-- emission order because a structure instruction carries the offset of the
-- instruction after its operand block, which is known only once the block has
-- been emitted; clauses are short enough that patching by index costs nothing.
data Enc = Enc
  { encCode :: [Int],
    encRefs :: [StreamRef]
  }

newtype M a = M {runM :: Enc -> (Enc, a)}

instance Functor M where
  fmap f (M m) = M $ \e -> case m e of (e', a) -> (e', f a)

instance Applicative M where
  pure a = M (\e -> (e, a))
  M mf <*> M ma = M $ \e -> case mf e of (e', f) -> case ma e' of (e'', a) -> (e'', f a)

instance Monad M where
  M m >>= k = M $ \e -> case m e of (e', a) -> runM (k a) e'

-- | One instruction: the opcode followed by its inline operands.
emit :: [Int] -> M ()
emit words_ = M $ \e -> (e {encCode = encCode e ++ words_}, ())

-- | The offset the next emitted word will occupy.
here :: M Int
here = M (\e -> (e, length (encCode e)))

-- | Fill in an operand emitted as a placeholder.
patch :: Int -> Int -> M ()
patch at value = M $ \e -> (e {encCode = replaceAt at value (encCode e)}, ())
  where
    replaceAt i x xs = take i xs ++ [x] ++ drop (i + 1) xs

-- | Add a side entry and return its index.
side :: StreamRef -> M Int
side entry = M $ \e -> (e {encRefs = entry : encRefs e}, length (encRefs e))

-- | Encode a compiled clause, or 'Nothing' when its head is outside the
-- fragment. The body never makes the whole clause unencodable: the first goal
-- that is out of the fragment becomes an escape, and the rest runs on the tree
-- interpreter with the same activation, barrier and continuation.
encodeClause :: Clause -> Maybe ClauseStream
encodeClause clause
  | not (all encodablePattern (clHead clause)) = Nothing
  -- A body that escapes at its first goal gets nothing from the stream: the
  -- dispatch would be paid and no tree work replaced. Leave the clause on the
  -- tree interpreter. This is what keeps `loop N <- N > 0, ...`, whose whole
  -- body is arithmetic, at the cost it had before the stream existed.
  | not (startsEncodably (clBody clause)) = Nothing
  | otherwise = Just (finish (fst (runM encode (Enc [] []))))
  where
    encode = do
      sequence_ [headArg i pattern | (i, pattern) <- zip [0 :: Int ..] (clHead clause)]
      goals (clBody clause)

    finish e =
      ClauseStream
        (IA.listArray (0, max 0 (length code - 1)) code)
        (IA.listArray (0, max 0 (length refs - 1)) refs)
      where
        code = encCode e
        refs = reverse (encRefs e)

    goals [] = emit [opProceed]
    goals (goal : rest) = do
      emit [opCheckBound]
      if encodableGoal goal
        then encodeGoal goal rest
        else escape (goal : rest)

    escape goals' = do
      entry <- side (SRefEscape goals')
      emit [opEscape, entry]

    encodeGoal goal rest = case goal of
      GTrue -> goals rest
      -- A conjunction is spliced: its goals are already flat.
      GAnd inner -> goals (inner ++ rest)
      GCut -> emit [opCut] >> goals rest
      GFail -> emit [opFail] >> goals rest
      GUnify a b -> do
        emit [opArgPrep, 2]
        putArg 0 a
        putArg 1 b
        emit [opDoUnify]
        goals rest
      GCall ref patterns trust -> do
        let arity = length patterns
        emit [opArgPrep, arity]
        sequence_ [putArg i pattern | (i, pattern) <- zip [0 :: Int ..] patterns]
        entry <- side (SRefCall ref trust)
        -- The last goal of a body is the tail call: it offers its own
        -- activation for reuse and continues in the caller's continuation.
        if null rest
          then emit [opExecute, entry, arity]
          else emit [opCall, entry, arity] >> goals rest
      _ -> escape (goal : rest)

    headArg i pattern = case pattern of
      PFirst off -> emit [opGetFirst, i, off]
      PSlot off -> emit [opGetVar, i, off]
      PWord w -> emit [opGetConst, i, w]
      -- Two first occurrences are matched cell to cell, as the tree's matching
      -- does for a two-argument structure.
      PStruct f [PFirst h, PFirst t] -> do
        entry <- side (SRefOccurs [])
        emit [opGetListFirst, i, entry, f, h, t]
      PStruct f children -> do
        entry <- side (SRefOccurs (repeatedSlots pattern))
        start <- here
        emit [opGetStruct, i, entry, f, length children, 0]
        unifyOperands children
        end <- here
        patch (start + 5) end
      -- Unreachable: 'encodeClause' refuses an arithmetic head pattern.
      PArith {} -> emit [opFail]

    unifyOperands [] = pure ()
    unifyOperands (child : rest) = unifyOperand child >> unifyOperands rest

    unifyOperand pattern = case pattern of
      PFirst off -> emit [opUF, off]
      PSlot off -> emit [opUV, off]
      PWord w -> emit [opUC, w]
      PStruct f [PFirst h, PFirst t] -> do
        entry <- side (SRefOccurs [])
        start <- here
        emit [opUSF, entry, f, h, t, start + 6]
      PStruct f children -> do
        entry <- side (SRefOccurs (repeatedSlots pattern))
        start <- here
        emit [opUS, entry, f, length children, 0]
        unifyOperands children
        end <- here
        patch (start + 4) end
      PArith {} -> emit [opFail]

    putArg i pattern = case pattern of
      PFirst off -> emit [opPutFirst, i, off]
      PSlot off -> emit [opPutVar, i, off]
      PWord w -> emit [opPutConst, i, w]
      PStruct f children -> do
        pushValues children
        emit [opPutStruct, i, f, length children]
      PArith {} -> emit [opFail]

    pushValues [] = pure ()
    pushValues (child : rest) = pushValue child >> pushValues rest

    pushValue pattern = case pattern of
      PFirst off -> emit [opPushFirst, off]
      PSlot off -> emit [opPushVar, off]
      PWord w -> emit [opPushConst, w]
      PStruct f children -> pushValues children >> emit [opPushStruct, f, length children]
      PArith {} -> emit [opFail]

-- | The repeated variables inside a head structure, once each, in order of
-- first appearance: the only parts of the structure that can already hold
-- the variable it is bound to.
repeatedSlots :: Pattern -> [Int]
repeatedSlots pattern = nub (go pattern)
  where
    go p = case p of
      PSlot off -> [off]
      PStruct _ children -> concatMap go children
      PArith _ _ children -> concatMap go children
      _ -> []

-- | Would the encoder emit an instruction for real work before reaching an
-- escape? Trivial goals are skipped by the encoder, so they are skipped here.
startsEncodably :: [Goal] -> Bool
startsEncodably goals = case dropWhile trivial goals of
  (goal : _) -> encodableGoal goal
  [] -> True
  where
    trivial GTrue = True
    trivial _ = False

encodablePattern :: Pattern -> Bool
encodablePattern pattern = case pattern of
  PArith {} -> False
  PStruct _ children -> all encodablePattern children
  _ -> True

-- | The goals the stream can execute in place, whose successor is a single
-- continuation rather than a goal list of their own.
encodableGoal :: Goal -> Bool
encodableGoal goal = case goal of
  GTrue -> True
  GAnd inner -> all encodableGoal inner
  GCut -> True
  GFail -> True
  GUnify a b -> small 2 [a, b]
  GCall _ patterns _ -> small (length patterns) patterns
  _ -> False
  where
    -- An arithmetic argument is evaluated (or built as data) by a path the
    -- stream does not implement, and the operand stack lives in the argument
    -- registers above the callee's arity, where an argument's construction
    -- pushes at most one word per node of its pattern. Refuse both.
    small arity patterns =
      not (any hasArith patterns) && arity + sum (map nodes patterns) < 1024
    nodes pattern' = case pattern' of
      PStruct _ children -> 1 + sum (map nodes children)
      _ -> 1
    hasArith pattern' = case pattern' of
      PArith {} -> True
      PStruct _ children -> any hasArith children
      _ -> False

candidateClauses :: Store -> Pred -> IO Candidates
candidateClauses !store p
  | not (pIndexed p) = pure (pAll p)
  | otherwise = do
      constrained <- readReg store rCLP
      if constrained /= 0
        then principalKeys store p False (pPrincipal p) (pAll p)
        else
          if pClauseCount p <= 1
            then pure (pAll p)
            else do
              pCells <- cellsPtr store
              evalDecisionTree store pCells p (pDecisionTree p)

evalDecisionTree :: Store -> Ptr Int -> Pred -> DecisionTree -> IO Candidates
evalDecisionTree !store !pCells p = go
  where
    go tree = case tree of
      DTLeaf !cands -> pure cands
      DTSwitchArg !i !allKey !fastMap !boxedMap !missTree !varTree -> do
        w <- readArg store i >>= derefPtr pCells
        let !t = tagOf w
        if t == tagRef
          then go varTree
          else
            if t == tagBox
              then do
                key <- keyOfWord store w
                case key of
                  Just (KFlt d) | isNaN d -> go varTree
                  Just k -> go (Map.findWithDefault missTree k boxedMap)
                  Nothing -> go varTree
              else do
                key <- if t == tagStr then funKey <$> peekAt pCells (valOf w) else pure w
                if key == allKey
                  then go varTree
                  else go (IM.findWithDefault missTree key fastMap)
      DTGroupArg !i !strTree !nonStrTree -> do
        w <- readArg store i >>= derefPtr pCells
        if tagOf w == tagStr then go strTree else go nonStrTree
      DTSwitchPath !i path !allKey !fastMap !boxedMap !missTree !varTree -> do
        found <- argumentAtPathPtr store pCells i path
        let !t = tagOf found
        if t == tagRef
          then go varTree
          else
            if t == tagBox
              then do
                key <- keyOfWord store found
                case key of
                  Just (KFlt d) | isNaN d -> go varTree
                  Just k -> go (Map.findWithDefault missTree k boxedMap)
                  Nothing -> go varTree
              else do
                key <- if t == tagStr then funKey <$> peekAt pCells (valOf found) else pure found
                if key == allKey
                  then go varTree
                  else go (IM.findWithDefault missTree key fastMap)
      DTGuard !g !passTree !failTree -> do
        ok <- evalGuardPtr store pCells g
        if ok then go passTree else go failTree
      DTFallback -> do
        selected <- principalKeys store p True (pPrincipal p) (pAll p)
        case selected of
          Candidates _ -> do
            refined <- decisionGroups store p (pDecisionGroups p) selected
            if pHasGuards p then keepGuards store p refined else pure refined
          _ -> pure selected

-- The selection steps are top-level functions: local ones closing over the
-- store and predicate would be allocated on every call.

-- | Once only one pure candidate remains, ordinary head/body execution
-- performs all remaining checks without allocating another alternative.
-- Constraints retain every principal decision: skipped head bindings can
-- otherwise change whether an error is exposed.
principalKeys :: Store -> Pred -> Bool -> [(Int, ArgIndex)] -> Candidates -> IO Candidates
principalKeys _ _ _ [] selected = pure selected
principalKeys store p pureCall ((i, index) : rest) selected = do
  w <- readArg store i >>= deref store
  if tagOf w == tagRef
    then principalKeys store p pureCall rest selected
    else
      if tagOf w == tagBox
        then do
          restricted <- lookupBoxed store index w
          case restricted of
            Nothing -> principalKeys store p pureCall rest selected
            Just candidates -> choose candidates
        else do
          key <- immediateKeyOf store w
          if key == aiAll index
            then principalKeys store p pureCall rest selected
            else choose (IM.findWithDefault (aiOpen index) key (aiFast index))
  where
    choose !candidates = case intersectCandidates p selected candidates of
      NoCandidate -> pure NoCandidate
      narrowed@(OneCandidate _) | pureCall -> pure narrowed
      narrowed -> principalKeys store p pureCall rest narrowed

-- | Bounded constructor decisions below the principal functors.
-- | Decisions argument by argument. Intersection is order-independent, so
-- grouping changes no selection; an argument that is still unbound has no
-- subterm to decide on, and its paths are skipped together.
decisionGroups :: Store -> Pred -> [(Int, [DecisionIndex])] -> Candidates -> IO Candidates
decisionGroups _ _ _ NoCandidate = pure NoCandidate
decisionGroups _ _ _ only@(OneCandidate _) = pure only
decisionGroups _ _ [] selected = pure selected
decisionGroups store p ((i, group) : rest) selected = do
  w <- readArg store i >>= deref store
  if tagOf w /= tagStr
    then decisionGroups store p rest selected
    else decisionKeys store p group selected >>= decisionGroups store p rest

decisionKeys :: Store -> Pred -> [DecisionIndex] -> Candidates -> IO Candidates
decisionKeys _ _ _ NoCandidate = pure NoCandidate
decisionKeys _ _ _ only@(OneCandidate _) = pure only
decisionKeys _ _ [] selected = pure selected
decisionKeys store p (DecisionIndex i path index : rest) selected = do
  found <- argumentAtPath store i path
  if tagOf found == tagRef
    then decisionKeys store p rest selected
    else
      if tagOf found == tagBox
        then do
          restricted <- lookupBoxed store index found
          let !narrowed = maybe selected (intersectCandidates p selected) restricted
          decisionKeys store p rest narrowed
        else do
          key <- immediateKeyOf store found
          if key == aiAll index
            then decisionKeys store p rest selected
            else do
              let !narrowed = intersectCandidates p selected (IM.findWithDefault (aiOpen index) key (aiFast index))
              decisionKeys store p rest narrowed

-- | A boxed key's candidates. NaN has no lawful ordered-map key: preserve
-- the ordinary unification path for it instead of making an index decision.
lookupBoxed :: Store -> ArgIndex -> Word' -> IO (Maybe Candidates)
lookupBoxed store index w = do
  key <- keyOfWord store w
  pure $ case key of
    Just (KFlt d) | isNaN d -> Nothing
    Just k -> Just (Map.findWithDefault (aiOpen index) k (aiBoxed index))
    Nothing -> Nothing

-- | The key of an immediate word or of a structure's functor, as the
-- index's 'aiFast' table is keyed.
immediateKeyOf :: Store -> Word' -> IO Int
immediateKeyOf store w
  | tagOf w == tagStr = funKey <$> readCell store (valOf w)
  | otherwise = pure w
{-# INLINE immediateKeyOf #-}

-- | Drop the candidates whose leading integer guard is known to fail. A
-- result equal to the input, empty or single is not rebuilt.
keepGuards :: Store -> Pred -> Candidates -> IO Candidates
keepGuards _ _ NoCandidate = pure NoCandidate
keepGuards store p only@(OneCandidate ordinal) = do
  pCells <- cellsPtr store
  ok <- guardHoldsPtr store pCells p ordinal
  pure $! if ok then only else NoCandidate
keepGuards store p selected@(Candidates ordinals) = do
  pCells <- cellsPtr store
  let n = numElements ordinals
      -- survivors, and the first one
      count !k !kept !first
        | k >= n = finish kept first
        | otherwise = do
            let ordinal = ordinals `unsafeAt` k
            ok <- guardHoldsPtr store pCells p ordinal
            if ok
              then count (k + 1) (kept + 1) (if kept == 0 then ordinal else first)
              else count (k + 1) kept first
      finish kept first
        | kept == n = pure selected
        | kept == 0 = pure NoCandidate
        | kept == 1 = pure $! pOne p `unsafeAt` first
        | otherwise = do
            survivors <- filterOrdinals pCells [unsafeAt ordinals k | k <- [0 .. n - 1]]
            pure (Candidates (IA.listArray (0, kept - 1) survivors))
  count 0 (0 :: Int) (0 :: Int)
  where
    filterOrdinals _ [] = pure []
    filterOrdinals pCells (ordinal : rest) = do
      ok <- guardHoldsPtr store pCells p ordinal
      if ok then (ordinal :) <$> filterOrdinals pCells rest else filterOrdinals pCells rest

guardHoldsPtr :: Store -> Ptr Int -> Pred -> Int -> IO Bool
guardHoldsPtr store !pCells p ordinal = case pIntGuards p `unsafeAt` ordinal of
  Nothing -> pure True
  Just g -> evalGuardPtr store pCells g
{-# INLINE guardHoldsPtr #-}

-- | Evaluate one guard with a pre-loaded cells pointer.
evalGuardPtr :: Store -> Ptr Int -> IntGuard -> IO Bool
evalGuardPtr store !pCells g = case g of
  IntGuard rel a b -> do
    x <- guardIntPtr store pCells a
    if x == planMiss
      then pure True
      else do
        y <- guardIntPtr store pCells b
        pure $!
          y == planMiss || case rel of
            RelGt -> x > y
            RelLt -> x < y
            RelGte -> x >= y
            RelLte -> x <= y
            RelEq -> x == y
            RelNe -> x /= y
  GuardSameTerm i p j q -> do
    w1 <- argumentAtPathPtr store pCells i p
    w2 <- argumentAtPathPtr store pCells j q
    if w1 == w2
      then pure True
      else do
        let !t1 = tagOf w1
            !t2 = tagOf w2
        if t1 == tagRef || t2 == tagRef
          then pure True
          else
            if t1 /= t2
              then pure False
              else
                if t1 == tagStr
                  then do
                    f1 <- peekAt pCells (valOf w1)
                    f2 <- peekAt pCells (valOf w2)
                    pure $! funKey f1 == funKey f2
                  else pure $! t1 == tagBox
  GuardDiffTerm i p j q -> do
    w1 <- argumentAtPathPtr store pCells i p
    w2 <- argumentAtPathPtr store pCells j q
    let !t1 = tagOf w1
    if w1 == w2 && (t1 == tagInt || t1 == tagAtm || t1 == tagChr)
      then pure False
      else pure True
  GuardTag i p wantTag -> do
    w <- argumentAtPathPtr store pCells i p
    let !t = tagOf w
    pure $! t == tagRef || t == wantTag || (wantTag == tagInt && t == tagBox)
{-# INLINE evalGuardPtr #-}

-- | A guard operand as an immediate integer, or 'planMiss'.
guardIntPtr :: Store -> Ptr Int -> GuardValue -> IO Int
guardIntPtr store !pCells v = case v of
  GuardInt n -> pure n
  GuardArg i path -> do
    w <- argumentAtPathPtr store pCells i path
    pure $! if tagOf w == tagInt then valOf w else planMiss
  GuardOp op a b -> do
    x <- guardIntPtr store pCells a
    if x == planMiss
      then pure planMiss
      else do
        y <- guardIntPtr store pCells b
        pure $! if y == planMiss then planMiss else planApply op x y

-- | No immediate integer is 'minBound', so it marks a plan that missed.
planMiss :: Int
planMiss = minBound

-- | 'evalFast''s binary operators and bounds over immediate integers.
planApply :: ArithOp -> Int -> Int -> Int
planApply !op !x !y = case op of
  OpPlus -> fits (x + y)
  OpMinus -> fits (x - y)
  OpMul
    | abs x < 2 ^ (30 :: Int) && abs y < 2 ^ (30 :: Int) -> x * y
    | otherwise -> planMiss
  OpDiv -> if y == 0 then planMiss else fits (x `div` y)
  OpMod -> if y == 0 then planMiss else x `mod` y
  OpMin -> min x y
  OpMax -> max x y
  _ -> planMiss
  where
    fits r = if r >= -(2 ^ (60 :: Int)) && r < 2 ^ (60 :: Int) then r else planMiss
{-# INLINE planApply #-}

-- | The intersection of two ascending selections. An input equal to the
-- result is returned itself, and a singleton is the shared one, so only a
-- strictly smaller intersection of two or more allocates.
intersectCandidates :: Pred -> Candidates -> Candidates -> Candidates
-- Every selection is a subset of all clauses, the first key's starting point.
intersectCandidates p (Candidates xs) right | numElements xs == pClauseCount p = right
intersectCandidates _ NoCandidate _ = NoCandidate
intersectCandidates _ _ NoCandidate = NoCandidate
intersectCandidates _ left@(OneCandidate x) right = if memberCandidates x right then left else NoCandidate
intersectCandidates _ left right@(OneCandidate y) = if memberCandidates y left then right else NoCandidate
intersectCandidates p left@(Candidates xs) right@(Candidates ys)
  | ny == pClauseCount p = left
  | kept == ny = right
  | kept == nx = left
  | kept == 0 = NoCandidate
  | kept == 1 = pOne p `unsafeAt` first
  | otherwise = Candidates (IA.listArray (0, kept - 1) (common 0 0))
  where
    nx = numElements xs
    ny = numElements ys
    (kept, first) = count 0 0 0 0
    count :: Int -> Int -> Int -> Int -> (Int, Int)
    count !i !j !c !f
      | i >= nx || j >= ny = (c, f)
      | otherwise =
          let x = xs `unsafeAt` i
              y = ys `unsafeAt` j
           in case compare x y of
                LT -> count (i + 1) j c f
                GT -> count i (j + 1) c f
                EQ -> count (i + 1) (j + 1) (c + 1) (if c == 0 then x else f)
    common !i !j
      | i >= nx || j >= ny = []
      | otherwise =
          let x = xs `unsafeAt` i
              y = ys `unsafeAt` j
           in case compare x y of
                LT -> common (i + 1) j
                GT -> common i (j + 1)
                EQ -> x : common (i + 1) (j + 1)

memberCandidates :: Int -> Candidates -> Bool
memberCandidates _ NoCandidate = False
memberCandidates x (OneCandidate y) = x == y
memberCandidates x (Candidates ys) = go 0
  where
    n = numElements ys
    go !k
      | k >= n = False
      | otherwise = case compare (ys `unsafeAt` k) x of
          LT -> go (k + 1)
          EQ -> True
          GT -> False

-- | Read at most the compiled path length. An unbound ancestor, a constant
-- or a different constructor arity cannot provide a child discriminator;
-- such a path reads as an unbound word, which no index or guard decides.
-- No recursive walk of runtime data occurs, including for cyclic data.
argumentAtPath :: Store -> Int -> [Int] -> IO Word'
argumentAtPath store position path = do
  pCells <- cellsPtr store
  argumentAtPathPtr store pCells position path
{-# INLINE argumentAtPath #-}

argumentAtPathPtr :: Store -> Ptr Int -> Int -> [Int] -> IO Word'
argumentAtPathPtr store !pCells position path = readArg store position >>= descend path
  where
    descend [] word = derefPtr pCells word
    descend (i : rest) word = do
      current <- derefPtr pCells word
      if tagOf current /= tagStr
        then pure (refWord 0)
        else do
          functor <- peekAt pCells (valOf current)
          if i >= funArity functor
            then pure (refWord 0)
            else peekAt pCells (valOf current + i + 1) >>= descend rest
{-# INLINE argumentAtPathPtr #-}

compileClause :: Ctx -> [P.Signature] -> S.Clause -> IO Clause
compileClause ctx sigs clause = do
  seen <- newIORef IS.empty
  headPatterns <- case S.clauseHead clause of
    Compound _ as -> mapM (compileHeadArg ctx seen) as
    _ -> pure []
  -- Facts that hold under every declared alternative at clause entry.
  writeIORef (ctxFacts ctx) IM.empty
  readIORef seen >>= writeIORef (ctxSeen ctx)
  forM_ (zip [0 ..] headPatterns) $ \(i, pattern) ->
    case entryFact sigs i of
      Just sort -> assumePattern ctx pattern sort
      Nothing -> pure ()
  originalBody <- compileBody ctx (S.clauseBody clause)
  let countedBody = case (S.clauseBody clause, originalBody) of
        ([Compound "findall" [template, inner, Var tmp], Compound "length" [Var used, Var result]],
         [GFindAll _ innerGoals _, _])
          | tmp == used, tmp /= result,
            tmp `notElem` S.termVarIds (S.clauseHead clause),
            tmp `notElem` S.termVarIds template, tmp `notElem` S.termVarIds inner,
            standardLength (ctxProgram ctx) -> [GCount innerGoals (PSlot result) originalBody]
        _ -> originalBody
      body = case S.clauseKey clause of
        Just ("assoc.get_assoc",3) | standardPredicates "std/assoc" [("assoc.get_assoc",3)] (ctxProgram ctx) ->
          [GAssoc False (map boundPattern headPatterns) originalBody]
        Just ("assoc.put_assoc",4) | not (null originalBody),
          standardPredicates "std/assoc" [("assoc.put_assoc",4),("assoc.std_assoc_height",2),("assoc.std_assoc_node",5),("assoc.std_assoc_balance",5)] (ctxProgram ctx) ->
          [GAssoc True (map boundPattern headPatterns) originalBody]
        _ -> countedBody
  trusted <-
    if null sigs
      then pure False
      else do
        facts <- readIORef (ctxFacts ctx)
        proven <- mapM (patternSort ctx facts) headPatterns
        pure (and [maybe False (\sort -> all (\sig -> subSort sort (argSort sig i)) sigs) p | (i, p) <- zip [0 ..] proven])
  let count = if S.clauseNVars clause == 0 && null body then 0 else max 1 (S.clauseNVars clause)
      headWrites = IS.fromList (concatMap firstSlots headPatterns)
      initialize = filter (`IS.notMember` headWrites) [0 .. count - 1]
  let compiled = Clause count initialize headPatterns body trusted Nothing
  pure compiled {clStream = encodeClause compiled}
  where
    boundPattern pattern = case pattern of
      PFirst offset -> PSlot offset
      PStruct f xs -> PStruct f (map boundPattern xs)
      PArith f op xs -> PArith f op (map boundPattern xs)
      _ -> pattern
    firstSlots pattern = case pattern of
      PFirst offset -> [offset]
      PStruct _ children -> concatMap firstSlots children
      PArith _ _ children -> concatMap firstSlots children
      _ -> []

-- Fusion may erase only the shipped, contract-free length implementation.
-- Check its dependencies too: a user can override any std helper.
standardLength :: P.Program -> Bool
standardLength = standardPredicates "std/list"
  [("length",2),("std_list_len_to",2),("std_list_len_from",2),("std_list_len_acc",3)]

-- The linker names a library predicate NS.name (the prelude keeps the bare
-- name unless the program defines it) and rewrites the names its clauses call
-- the same way. Each key is looked up exactly as given, so a caller names the
-- predicate a call really reaches; it is the shipped one when its clauses are
-- the module's own once that namespace is taken off.
standardPredicates :: String -> [PredKey] -> P.Program -> Bool
standardPredicates moduleName keys program = case standardModule moduleName of
  Left _ -> False
  Right items -> all same keys
    where
      shipped (name, arity) = [cl | item <- items, S.TLClause cl <- [S.locatedItem item],
                                    S.clauseKey cl == Just (libraryLocal moduleName name, arity)]
      same key = case P.lookupPred key program of
        Just p -> null (P.predDecls p) && not (P.predIsDynamic program p) &&
          map local (IM.elems (P.predClauses p)) == shipped key
        Nothing -> False
      local cl = cl { S.clauseHead = unqualify (S.clauseHead cl), S.clauseBody = map unqualify (S.clauseBody cl) }
      unqualify term = case term of
        Atom name -> Atom (libraryLocal moduleName name)
        Compound name args -> Compound (libraryLocal moduleName name) (map unqualify args)
        _ -> term

-- "std/assoc" names its predicates "assoc.NAME".
libraryPrefix :: String -> String
libraryPrefix moduleName = reverse (takeWhile (/= '/') (reverse moduleName)) ++ "."

libraryLocal :: String -> String -> String
libraryLocal moduleName name = fromMaybe name (stripPrefix (libraryPrefix moduleName) name)

argSort :: P.Signature -> Int -> S.Sort
argSort sig i = case drop i (P.sigArgs sig) of
  S.ArgSpec sort _ : _ -> sort
  [] -> S.SAny

argMode :: P.Signature -> Int -> S.Mode
argMode sig i = case drop i (P.sigArgs sig) of
  S.ArgSpec _ mode : _ -> mode
  [] -> S.ModeInOut

-- | The sort an argument is known to have, ground, at clause entry: it is
-- an input in every declared alternative, with the join of their sorts.
entryFact :: [P.Signature] -> Int -> Maybe S.Sort
entryFact [] _ = Nothing
entryFact sigs i
  | all (\sig -> argMode sig i == S.ModeIn) sigs = Just (foldr (joinSort . (`argSort` i)) S.SNone sigs)
  | otherwise = Nothing

-- | The sort a callee's argument is known to have, ground, after the call:
-- an output in every alternative, with the join of their sorts.
outputFact :: [P.Signature] -> Int -> Maybe S.Sort
outputFact [] _ = Nothing
outputFact sigs i
  | all (\sig -> argMode sig i == S.ModeOut) sigs = Just (foldr (joinSort . (`argSort` i)) S.SNone sigs)
  | otherwise = Nothing

-- | Record that a pattern is ground with the given sort: variables get the
-- fact, list cells distribute it to head and tail.
assumePattern :: Ctx -> Pattern -> S.Sort -> IO ()
assumePattern ctx pattern sort = case pattern of
  PSlot v -> modifyIORef' (ctxFacts ctx) (IM.insertWith (\_ old -> old) v sort)
  PFirst v -> modifyIORef' (ctxFacts ctx) (IM.insertWith (\_ old -> old) v sort)
  PWord _ -> pure ()
  PStruct f [h, t]
    | f == ctxCons ctx -> case sort of
        S.SList element -> assumePattern ctx h element >> assumePattern ctx t sort
        _ -> assumePattern ctx h S.SAny >> assumePattern ctx t S.SAny
  PStruct _ children -> mapM_ (\c -> assumePattern ctx c S.SAny) children
  PArith _ _ children -> mapM_ (\c -> assumePattern ctx c S.SNum) children

-- | The sort of a pattern that is provably ground under the facts.
patternSort :: Ctx -> IM.IntMap S.Sort -> Pattern -> IO (Maybe S.Sort)
patternSort ctx facts pattern = case pattern of
  PSlot v -> pure (IM.lookup v facts)
  PFirst v -> pure (IM.lookup v facts)
  PWord w -> Just <$> constantSort ctx w
  PStruct f [h, t]
    | f == ctxCons ctx -> do
        sh <- patternSort ctx facts h
        st <- patternSort ctx facts t
        pure $ case (sh, st) of
          (Just a, Just (S.SList b)) -> Just (S.SList (joinSort a b))
          (Just _, Just _) -> Just S.SAny
          _ -> Nothing
  PStruct _ children -> do
    sorts <- mapM (patternSort ctx facts) children
    pure (if all (/= Nothing) sorts then Just S.SAny else Nothing)
  PArith _ _ children -> do
    sorts <- mapM (patternSort ctx facts) children
    pure $ if any (== Nothing) sorts then Nothing
      else Just (if all (== Just S.SInt) sorts then S.SInt else S.SNum)

constantSort :: Ctx -> Word' -> IO S.Sort
constantSort ctx w
  | w == ctxNil ctx = pure (S.SList S.SNone)
  | otherwise = case tagOf w of
      t | t == tagInt -> pure S.SInt
        | t == tagAtm -> pure S.SAtom
        | t == tagChr -> pure S.SChar
        | t == tagBox -> do
            value <- boxedIn (ctxSymbols ctx) w
            pure $ case value of
              BInt _ -> S.SInt
              BFlt _ -> S.SFloat
              BStr _ -> S.SStr
        | otherwise -> pure S.SAny

exprSort :: IM.IntMap S.Sort -> Expr -> S.Sort
exprSort facts expr = case expr of
  EImm _ -> S.SInt
  EBig _ -> S.SInt
  EFlt _ -> S.SFloat
  EPat (PSlot v) -> maybe S.SNum numeric (IM.lookup v facts)
  EPat (PFirst v) -> maybe S.SNum numeric (IM.lookup v facts)
  EPat _ -> S.SNum
  EOp _ operands -> if all ((== S.SInt) . exprSort facts) operands then S.SInt else S.SNum
  where
    numeric S.SInt = S.SInt
    numeric S.SFloat = S.SFloat
    numeric _ = S.SNum

-- | Facts and seen slots are saved around sub-bodies: nothing established
-- inside a branch holds after it, while anything bound inside may be bound.
isolated :: Ctx -> IO a -> IO a
isolated ctx action = do
  facts <- readIORef (ctxFacts ctx)
  result <- action
  writeIORef (ctxFacts ctx) facts
  pure result

noteSlot :: Ctx -> Pattern -> IO ()
noteSlot ctx pattern = case pattern of
  PSlot v -> modifyIORef' (ctxSeen ctx) (IS.insert v)
  PFirst v -> modifyIORef' (ctxSeen ctx) (IS.insert v)
  PStruct _ children -> mapM_ (noteSlot ctx) children
  PArith _ _ children -> mapM_ (noteSlot ctx) children
  PWord _ -> pure ()

compileHeadArg :: Ctx -> IORef IS.IntSet -> Term -> IO Pattern
compileHeadArg ctx seen term = case term of
  Var v -> do
    known <- readIORef seen
    if IS.member v known
      then pure (PSlot v)
      else modifyIORef' seen (IS.insert v) >> pure (PFirst v)
  Compound f as -> do
    fid <- internFunctor (ctxSymbols ctx) f (length as)
    PStruct (funWord fid (length as)) <$> mapM (compileHeadArg ctx seen) as
  _ -> PWord <$> constantWord (ctxSymbols ctx) term

constantWord :: Symbols -> Term -> IO Word'
constantWord syms term = case term of
  Atom a -> atmWord <$> internAtom syms a
  IntLit n
    | fitsImmediate n -> pure (intWord (fromInteger n))
    | otherwise -> boxIn syms (BInt n)
  FloatLit d -> boxIn syms (BFlt d)
  CharLit c -> pure (chrWord (fromEnum c))
  StrLit s -> boxIn syms (BStr s)
  _ -> fail "constantWord: not a constant"

-- | Goal arguments: slots, constants, structures, and arithmetic structures
-- that the reference would evaluate before the call.
compileArg :: Ctx -> Term -> IO Pattern
compileArg ctx term = do
  pattern <- compileArg' ctx term
  noteSlot ctx pattern
  pure pattern

compileArg' :: Ctx -> Term -> IO Pattern
compileArg' ctx term = case term of
  Var v -> pure (PSlot v)
  Compound f as -> do
    fid <- internFunctor (ctxSymbols ctx) f (length as)
    args <- mapM (compileArg' ctx) as
    pure $ case arithOp f (length as) of
      Just op -> PArith (funWord fid (length as)) op args
      Nothing -> PStruct (funWord fid (length as)) args
  _ -> PWord <$> constantWord (ctxSymbols ctx) term

arithFunctors :: [(String, Int, ArithOp)]
arithFunctors =
  [ ("plus", 2, OpPlus), ("minus", 2, OpMinus), ("mul", 2, OpMul), ("div", 2, OpDiv),
    ("mod", 2, OpMod), ("^", 2, OpPow), ("neg", 1, OpNeg), ("abs", 1, OpAbs),
    ("min", 2, OpMin), ("max", 2, OpMax)
  ]

arithOp :: String -> Int -> Maybe ArithOp
arithOp f n = case [op | (name, arity, op) <- arithFunctors, name == f, arity == n] of
  (op : _) -> Just op
  [] -> Nothing

compileExpr :: Ctx -> Term -> IO Expr
compileExpr ctx term = case term of
  IntLit n | fitsImmediate n -> pure (EImm (fromInteger n))
  IntLit n -> pure (EBig n)
  FloatLit d -> pure (EFlt d)
  Compound f as | Just op <- arithOp f (length as) -> EOp op <$> mapM (compileExpr ctx) as
  _ -> EPat <$> compileArg ctx term

compileBody :: Ctx -> [Term] -> IO [Goal]
compileBody ctx = mapM (compileGoal ctx) . concatMap flatten
  where
    flatten (Compound "," [a, b]) = flatten a ++ flatten b
    flatten t = [t]

compileGoal :: Ctx -> Term -> IO Goal
compileGoal ctx term = case term of
  Var v -> pure (GCallDyn True (PSlot v) [])
  Atom "true" -> pure GTrue
  Atom "fail" -> pure GFail
  Atom "!" -> pure GCut
  Atom "nl" -> pure GNl
  Compound "$cut" [IntLit _] -> pure GCut
  Compound "," [_, _] -> GAnd <$> body term
  Compound ";" [Compound "->" [c, t], e] -> isolated ctx (GIf <$> body c <*> body t <*> (Just <$> body e))
  Compound ";" [a, b] -> isolated ctx (GOr <$> body a <*> body b)
  Compound "->" [c, t] -> isolated ctx (GIf <$> body c <*> body t <*> pure Nothing)
  Compound "not" [g] -> isolated ctx (GNot <$> body g)
  Compound "once" [g] -> isolated ctx (GOnce <$> body g)
  Compound "forall" [c, a] -> isolated ctx $ do
    cg <- body c
    ag <- body a
    pure (GNot (cg ++ [GNot ag]))
  Compound "findall" [tmpl, g, l] -> GFindAll <$> arg tmpl <*> isolated ctx (body g) <*> arg l
  Compound "call" (p : args) -> GCallDyn False <$> arg p <*> mapM arg args
  Compound "unify" [a, b] -> do
    pa <- arg a
    pb <- arg b
    facts <- readIORef (ctxFacts ctx)
    sb <- patternSort ctx facts pb
    sa <- patternSort ctx facts pa
    forM_ sb (assumePattern ctx pa)
    forM_ sa (assumePattern ctx pb)
    pure (GUnify pa pb)
  Compound "equiv" [a, b] -> GEquiv <$> arg a <*> arg b
  Compound "neq" [a, b] -> GNeq <$> arg a <*> arg b
  Compound "is" [a, b] -> do
    pa <- arg a
    expr <- compileExpr ctx b
    facts <- readIORef (ctxFacts ctx)
    assumePattern ctx pa (exprSort facts expr)
    pure (GIs pa expr (exprPlan expr))
  Compound "gt" [a, b] -> comparison CmpGt a b
  Compound "lt" [a, b] -> comparison CmpLt a b
  Compound "gte" [a, b] -> comparison CmpGte a b
  Compound "lte" [a, b] -> comparison CmpLte a b
  Compound "var" [x] -> GCheck CkVar <$> arg x
  Compound "nonvar" [x] -> GCheck CkNonvar <$> arg x
  Compound "ground" [x] -> checked CkGround S.SAny x
  Compound "is_int" [x] -> checked CkInt S.SInt x
  Compound "is_float" [x] -> checked CkFloat S.SFloat x
  Compound "is_num" [x] -> checked CkNum S.SNum x
  Compound "is_str" [x] -> GCheck CkStr <$> arg x
  Compound "is_atom" [x] -> GCheck CkAtom <$> arg x
  Compound "is_char" [x] -> GCheck CkChar <$> arg x
  Compound "is_list" [x] -> GCheck CkList <$> arg x
  Compound "write" [x] -> GWrite False <$> arg x
  Compound "print" [x] -> GWrite False <$> arg x
  Compound "writeln" [x] -> GWrite True <$> arg x
  Compound "phrase" [nt, l] -> GPhrase <$> arg nt <*> arg l
  Compound "phrase_from_file" [nt, path] -> GPhraseFile <$> arg nt <*> arg path
  Compound "emit" [nt] -> GEmit <$> arg nt
  Compound "minimize" [cost, Compound "label" [vs]] -> compileGoal ctx (Compound "$label_min" [cost, vs])
  Compound "minimize" [cost, g] -> GMinimize <$> arg cost <*> isolated ctx (body g)
  Compound "assert" [t] -> GAssert <$> arg t
  Compound "retract" [t] -> GRetract <$> arg t
  Compound "retractall" [t] -> GRetractAll <$> arg t
  Compound f as
    | f `elem` attributeNames -> pure (GUnsupported term)
    | (f, length as) `elem` leafBuiltins -> GLeaf f <$> mapM arg as
    | f `elem` constraintBuiltins -> GLeaf f <$> mapM arg as
    | otherwise -> userCall f as
  Atom f -> userCall f []
  _ -> pure (GError (TypeError "callable goal" term))
  where
    body t = compileBody ctx [t]
    arg = compileArg ctx
    checked check sort x = do
      px <- arg x
      assumePattern ctx px sort
      pure (GCheck check px)
    comparison op a b = do
      ea <- compileExpr ctx a
      eb <- compileExpr ctx b
      pure (GCmp op ea eb (exprPlan ea) (exprPlan eb))
    userCall f as = case Map.lookup (f, length as) (ctxPreds ctx) of
      Just ref
        | Just p <- P.lookupPredOrDefault (f, length as) (ctxProgram ctx), P.predIsTabled (ctxProgram ctx) p ->
            GTabled ref <$> mapM arg as
        | otherwise -> do
            let sigs = maybe [] P.predDecls (P.lookupPredOrDefault (f, length as) (ctxProgram ctx))
            seenBefore <- readIORef (ctxSeen ctx)
            patterns <- mapM arg as
            facts <- readIORef (ctxFacts ctx)
            sorts <- mapM (patternSort ctx facts) patterns
            let fresh pattern = case pattern of
                  PSlot v -> not (IS.member v seenBefore)
                  _ -> False
                selectable sig = and [maybe False (const True) sort | (i, sort) <- zip [0 :: Int ..] sorts, argMode sig i == S.ModeIn]
                trust = case [k | (k, sig) <- zip [0 ..] sigs, selectable sig] of
                  (k : _) ->
                    let sig = sigs !! k
                     in Just (Trust k [maybe (fresh pattern) (\sort -> subSort sort (argSort sig i)) msort
                                      | (i, pattern, msort) <- zip3 [0 ..] patterns sorts])
                  [] -> Nothing
            -- The callee's verified or proven contract gives its outputs.
            forM_ (zip [0 ..] patterns) $ \(i, pattern) -> forM_ (outputFact sigs i) (assumePattern ctx pattern)
            target <- specializeFold ctx f as ref
            pure (GCall target patterns trust)
      Nothing
        | P.nameHasFlag (ctxProgram ctx) f S.FlagDynamic -> GCallFacts (f, length as) <$> mapM arg as
        | otherwise -> pure (GError (UnknownPredicate (f, length as)))

-- | Whether 'compileGoal' treats a goal of this name and arity as anything
-- other than a call to a program predicate.
coreBuiltinGoal :: String -> Int -> Bool
coreBuiltinGoal f n =
  (f, n) `elem` special || (f, n) `elem` leafBuiltins || f `elem` constraintBuiltins
  where
    special =
      [ ("true", 0), ("fail", 0), ("!", 0), ("nl", 0), ("$cut", 1), (",", 2), (";", 2), ("->", 2),
        ("not", 1), ("once", 1), ("forall", 2), ("findall", 3), ("unify", 2), ("equiv", 2), ("neq", 2), ("is", 2),
        ("gt", 2), ("lt", 2), ("gte", 2), ("lte", 2), ("var", 1), ("nonvar", 1), ("ground", 1), ("is_int", 1),
        ("is_float", 1), ("is_num", 1), ("is_str", 1), ("is_atom", 1), ("is_char", 1), ("is_list", 1),
        ("write", 1), ("print", 1), ("writeln", 1), ("emit", 1), ("minimize", 2), ("assert", 1), ("retract", 1),
        ("retractall", 1), ("phrase", 2), ("phrase", 3), ("phrase_from_file", 2), ("phrase_from_file", 3)
      ]
        ++ [("call", k) | k <- [1 .. 9]]

-- Compile a private copy of the shipped fold loop for a literal callback.
-- Keep its four arguments, calling convention and ordinary callback call.
-- The recursive edge points to the copy only inside this compile context.
specializeFold :: Ctx -> String -> [Term] -> PredRef -> IO PredRef
specializeFold ctx "foldl" [Atom callback, _, _, _] _
  | Just cache <- ctxFolds ctx
    , let program = ctxProgram ctx
          key = ("foldl", 4)
          privateName = "$foldl:" ++ callback
          privateKey = (privateName, 4)
    , standardPredicates "std/list" [key] program
    , Just loop <- P.lookupPred key program
    , not (P.predIsTabled program loop)
    , Just callee <- P.lookupPred (callback, 3) program
    , plainUserCall callback 3
    , not (P.nameHasFlag program callback S.FlagDynamic || P.predIsTabled program callee)
    , Nothing <- P.lookupPred privateKey program
    , Map.notMember privateName (P.progNameFlags program) = modifyMVar cache $ \copies ->
      case Map.lookup callback copies of
        Just ref -> pure (copies, ref)
        Nothing -> do
          let specialize (Compound "call" (Var _ : args)) = Compound callback args
              specialize (Compound "foldl" args) = Compound privateName args
              specialize term = term
              rename cl = cl { S.clauseHead = specialize (S.clauseHead cl),
                               S.clauseBody = map specialize (S.clauseBody cl) }
              copy = loop { P.predKey = privateKey, P.predFlags = P.effectiveFlags program loop, P.predClauses = IM.map rename (P.predClauses loop) }
              localProgram = program { P.progPreds = Map.insert privateKey copy (P.progPreds program) }
          ref <- newIORef (error "fold loop compiled later")
          facts <- newIORef IM.empty
          seen <- newIORef IS.empty
          let local = ctx { ctxProgram = localProgram, ctxPreds = Map.insert privateKey ref (ctxPreds ctx),
                            ctxFacts = facts, ctxSeen = seen, ctxFolds = Nothing }
          compiled <- compilePred local copy
          writeIORef ref compiled
          pure (Map.insert callback ref copies, ref)
specializeFold _ _ _ original = pure original

-- | Whether a goal with this name and arity reaches an ordinary user
-- predicate call in 'compileGoal', rather than a control construct or a
-- builtin. A dynamic call of such a goal may call the predicate directly.
plainUserCall :: String -> Int -> Bool
plainUserCall f n =
  not (f `elem` attributeNames || f `elem` constraintBuiltins || (f, n) `elem` leafBuiltins
        || f == "call" || (f, n) `elem` special)
  where
    special =
      [ ("true", 0), ("fail", 0), ("!", 0), ("nl", 0), ("$cut", 1), (",", 2), (";", 2), ("->", 2),
        ("not", 1), ("once", 1), ("forall", 2), ("findall", 3), ("unify", 2), ("equiv", 2), ("neq", 2),
        ("is", 2), ("gt", 2), ("lt", 2), ("gte", 2), ("lte", 2), ("phrase", 2), ("phrase_from_file", 2), ("minimize", 2) ]
        ++ [ (c, 1) | c <- [ "var", "nonvar", "ground", "is_int", "is_float", "is_num", "is_str", "is_atom", "is_char",
                             "is_list", "write", "print", "writeln", "emit", "assert", "retract", "retractall" ] ]

-- | Builtins whose reference implementation is a pure function of their
-- arguments (and the preloaded files): run through 'GLeaf'.
leafBuiltins :: [(String, Int)]
leafBuiltins =
  [ ("std_native_between",3), ("std_native_msort",2), ("std_native_sort",2), ("std_native_sort_by",4), ("std_native_bagof",3), ("std_native_setof",3), ("functor",3), ("arg",3), ("univ",2), ("copy_term",2), ("term_variables",2), ("compare",3), ("clause",2),
    ("str_concat", 3), ("str_length", 2), ("str_chars", 2), ("str_atom", 2), ("str_num", 2),
    ("str_upper", 2), ("str_lower", 2), ("str_lines", 2), ("term_str", 2), ("char_code", 2),
    ("read_file", 2), ("fmt", 4), ("wr", 3), ("sp", 2), ("nl", 2), ("seq", 3), ("padl", 4), ("padr", 4)
  ]

-- | Goals that post to or search the constraint store: also delegated to
-- the reference implementation, with the store passed in and out.
constraintBuiltins :: [String]
constraintBuiltins =
  [ "int_eq", "fd_ne", "fd_le", "fd_lt", "fd_ge", "fd_gt", "reify", "in", "label", "$label_min",
    "all_different"
  ]

-- | Compile a goal that a running program handed to @call/N@. The caller
-- exports it with its distinct unbound cells numbered @0, 1, ...@ and runs
-- the result in an activation block whose slots alias those cells, so no
-- plan ever holds a raw address.
compileGoalTerm :: Symbols -> P.Program -> Map.Map PredKey PredRef -> Term -> IO Goal
compileGoalTerm syms program preds term = do
  problems <- newIORef []
  facts <- newIORef IM.empty
  seen <- newIORef IS.empty
  nilW <- atmWord <$> internAtom syms "nil"
  consW <- (\f -> funWord f 2) <$> internFunctor syms "cons" 2
  compileGoal (Ctx syms program preds True Nothing problems facts seen consW nilW) term
