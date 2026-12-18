-- | Does a program negate through a tabled recursive cycle?
--
-- A predicate that reaches itself through at least one negation has no
-- two-valued least model: its meaning is the well-founded model, in which a
-- goal is true, false or undefined. Only the reference engine evaluates
-- that model, so such programs are routed to it. Programs whose negation is
-- stratified, and cycles that contain no tabled predicate (plain SLDNF
-- resolution, as in Prolog), are unaffected.
--
-- The check is conservative. A goal that is a variable at analysis time may
-- call any predicate whose name is mentioned as data somewhere in the
-- program, and every call below a negation counts as negative.
module Infera.Stratification
  ( needsWellFounded,
    needsReference,
    negativeCycles,
    attributeTrigger,
    reachesAttributes,
  )
where

import Data.Graph (SCC (..), stronglyConnComp)
import Data.IORef
import qualified Data.IntMap.Strict as IM
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import Infera.AttributeSupport (attributeNames, isAttributeName)
import Infera.Error (showPredKey)
import Infera.Program
import Infera.Syntax
import System.IO.Unsafe (unsafePerformIO)
import System.Mem.StableName

data Node = P PredKey | Attr String | Unknown deriving (Eq, Ord, Show)

-- | Shared call graph for stratification and attribute reachability.
-- Every predicate node points to its static callees (and to 'Attr' nodes for
-- direct attribute builtins/hooks). 'Unknown' represents a variable goal and
-- conservatively reaches every predicate or attribute builtin whose name
-- appears as data in the program or in the extra query goals.
callGraph :: Program -> [Term] -> (Map.Map Node (Set.Set (Node, Bool)), Term -> [(Node, Bool)])
callGraph prog extraGoals = (graph, edges False)
  where
    preds = programPreds prog
    keys = Set.fromList (map predKey preds)
    hasCoroutineDif = Set.member ("coroutine.std_coroutine_dif", 2) keys
    clauses = [cl | p <- preds, cl <- IM.elems (predClauses p)]
    mentioned =
      Set.fromList
        ( concat
            [ concatMap dataNames (argsOf (clauseHead cl)) ++ concatMap goalData (clauseBody cl)
            | cl <- clauses
            ]
            ++ concatMap goalData extraGoals
        )
    unknownTargets =
      Set.fromList
        ( [(P k, False) | k@(name, _) <- Set.toList keys, Set.member name mentioned]
            ++ [(Attr n, False) | n <- attributeNames, Set.member n mentioned]
        )
    graph =
      Map.fromListWith Set.union $
        (Unknown, unknownTargets)
          : [ ( P (predKey p),
                Set.fromList
                  ( [(Attr (fst (predKey p)), False) | isAttributeName (fst (predKey p))]
                      ++ concatMap (edges False) (clauseBody cl)
                  )
              )
            | p <- preds,
              cl <- IM.elems (predClauses p)
            ]
    argsOf (Compound _ xs) = xs
    argsOf _ = []
    dataNames t = case t of
      Atom n -> [n]
      Compound n xs -> n : concatMap dataNames xs
      _ -> []
    goalData g = case g of
      Compound f xs | f `elem` control -> concatMap goalData xs
      Compound _ xs -> concatMap dataNames xs
      _ -> []
    control = [",", ";", "->", "not", "once", "forall"]
    edges neg g = case g of
      Var _ -> [(Unknown, neg)]
      Compound f [a, b] | f `elem` [",", ";", "->"] -> edges neg a ++ edges neg b
      Compound "not" [a] -> edges True a
      Compound "forall" [a, b] -> edges True a ++ edges True b
      Compound "once" [a] -> edges neg a
      Compound "findall" [_, a, _] -> edges neg (strip a)
      Compound f [_, a, _] | f `elem` ["bagof", "setof", "std_native_bagof", "std_native_setof"] -> edges neg (strip a)
      Compound "minimize" [_, a] -> edges neg a
      Compound "call" (p : args) -> closure neg p (length args)
      Compound "phrase" (p : _) -> closure neg p 2
      Compound f [p] | f == "say" -> closure neg p 2
      Compound "neq" [_, _] | hasCoroutineDif -> [(P ("coroutine.std_coroutine_dif", 2), neg)]
      Compound f xs -> callee neg (f, length xs)
      Atom f -> callee neg (f, 0)
      _ -> []
    strip (Compound "^" [_, g]) = strip g
    strip g = g
    closure neg p extra = case p of
      Atom f -> callee neg (f, extra)
      Compound f xs
        | f `elem` control -> edges neg p
        | otherwise -> callee neg (f, length xs + extra)
      _ -> [(Unknown, neg)]
    callee neg k@(f, _)
      | isAttributeName f = [(Attr f, neg)]
      | Set.member k keys = [(P k, neg)]
      | otherwise = []

-- | The tabled predicates of every cycle that passes through a negation.
negativeCycles :: Program -> [[PredKey]]
negativeCycles prog =
  [ [k | P k <- members]
  | CyclicSCC members <- stronglyConnComp [(n, n, Set.toList (Set.map fst es)) | (n, es) <- Map.toList graph],
    let inside = Set.fromList members,
    any (\n -> any (\(target, negative) -> negative && Set.member target inside) (Set.toList (Map.findWithDefault Set.empty n graph))) members,
    any tabled members
  ]
  where
    (graph, _) = callGraph prog []
    tabled (P k) = maybe False (predIsTabled prog) (lookupPred k prog)
    tabled _ = False

-- | If the given goals can reach an attribute predicate in the call graph,
-- return a human-readable name for the predicate that causes the routing.
attributeTrigger :: Program -> [Term] -> Maybe String
attributeTrigger prog goals = bfs Set.empty [(n, Nothing) | g <- goals, (n, _) <- goalEdges g]
  where
    (graph, goalEdges) = callGraph prog goals
    bfs _ [] = Nothing
    bfs seen ((node, cause) : rest)
      | Set.member node seen = bfs seen rest
      | otherwise = case node of
          Attr name -> Just (maybe name id cause)
          P k ->
            let label = Just (maybe (showPredKey k) id cause)
                next = [(m, label) | (m, _) <- Set.toList (Map.findWithDefault Set.empty node graph)]
             in bfs (Set.insert node seen) (rest ++ next)
          Unknown ->
            let next = [(m, cause) | (m, _) <- Set.toList (Map.findWithDefault Set.empty node graph)]
             in bfs (Set.insert node seen) (rest ++ next)

reachesAttributes :: Program -> [Term] -> Bool
reachesAttributes prog goals = isJust (attributeTrigger prog goals)

{-# NOINLINE cache #-}
cache :: IORef (Maybe (StableName (Map.Map PredKey Pred), Bool))
cache = unsafePerformIO (newIORef Nothing)

-- | True when the program needs the well-founded semantics. The latest
-- answer is remembered for the program's predicate map.
needsWellFounded :: Program -> Bool
needsWellFounded prog = unsafePerformIO $ do
  name <- makeStableName $! progPreds prog
  previous <- readIORef cache
  case previous of
    Just (old, answer) | old == name -> pure answer
    _ -> do
      let answer = not (null (negativeCycles prog))
      answer `seq` writeIORef cache (Just (name, answer))
      pure answer
{-# NOINLINE needsWellFounded #-}

-- | Programs that only the reference engine runs: attributed variables
-- reachable from the goals, or negation through tabled recursion.
needsReference :: Program -> [Term] -> Bool
needsReference prog goals = reachesAttributes prog goals || needsWellFounded prog
