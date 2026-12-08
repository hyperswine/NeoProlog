-- | Negation through tabled recursion: the well-founded semantics
-- (docs/2026-12-08-WELL-FOUNDED.md).
{-# LANGUAGE OverloadedStrings #-}
module WellFoundedTest (wellFoundedGroup) where

import Control.Monad (forM_)
import Data.List (sort)
import qualified Data.Set as Set
import Hedgehog
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Infera.Engine (runInfera, loadProgramText)
import qualified Infera.Engine.Reference as Reference
import Infera.Stratification (negativeCycles, needsWellFounded)
import Infera.Syntax (parseQuery, queryGoals, queryNVars)

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

answers :: String -> String -> PropertyT IO [String]
answers source query = do
  annotate source
  annotate query
  evalEither (runInfera source query)

-- Two rules that deny each other, a rule that denies itself, and goals
-- built on them.
prop_undefined :: Property
prop_undefined = unit $ do
  let source = unlines
        [ "p <- not q.", "q <- not p.", "r <- not r.",
          "s <- not t.", "t <- 1 = 2.", "u <- not s.",
          "v <- p.", "w <- not p, not q.", "x <- s, not r." ]
  forM_ [("p", "undefined."), ("q", "undefined."), ("r", "undefined."), ("s", "true."), ("u", "false."),
         ("v", "undefined."), ("w", "undefined."), ("x", "undefined."), ("not p", "undefined."),
         ("not (not s)", "true."), ("forall p q", "undefined.")] $ \(query, expected) -> do
    result <- answers source (query ++ "?")
    result === [expected]

-- A game with a drawn cycle: answers carry their truth value, true ones
-- first, and a collection over an undefined answer is undefined.
prop_win_game :: Property
prop_win_game = unit $ do
  let source = unlines
        ["move a b.", "move b a.", "move b c.", "move c d.", "win X <- move X Y, not (win Y)."]
  result <- answers source "win X?"
  result === ["X = c", "X = a (undefined)", "X = b (undefined)"]
  ground <- answers source "win c, not (win d)?"
  ground === ["true."]
  collected <- answers source "findall X (win X) L?"
  collected === ["L = [c, a, b] (undefined)"]
  -- On a board without a cycle every position is decided.
  let chain = unlines (["move " ++ show i ++ " " ++ show (i + 1) ++ "." | i <- [0 :: Int .. 40]] ++ ["win X <- move X Y, not (win Y)."])
  decided <- answers chain "findall X (win X) L, length L N?"
  assert (all (not . hasUndefined) decided)
  assert (any (endsWith "N = 21") decided)
  where
    hasUndefined line = endsWith "(undefined)" line
    endsWith suffix line = drop (length line - length suffix) line == suffix

-- Only cycles that hold a tabled predicate need the model; stratified
-- negation and untabled recursion keep their engines.
prop_routing :: Property
prop_routing = unit $ do
  flagged <- evalEither (loadProgramText "win X <- move X Y, not (win Y).\nmove a b.")
  negativeCycles flagged === [[("win", 1)]]
  stratified <- evalEither (loadProgramText (unlines
    ["edge 1 2.", "node 1.", "reach X Y <- edge X Y.", "reach X Y <- reach X Z, edge Z Y.",
     "apart X Y <- node X, node Y, not (reach X Y)."]))
  assert (not (needsWellFounded stratified))
  untabled <- evalEither (loadProgramText "even : notable.\neven 0.\neven N <- N > 0, M is N - 1, not (even M).")
  assert (not (needsWellFounded untabled))
  closure <- evalEither (loadProgramText "holds G <- call G.\nodd <- not (holds odd).")
  assert (needsWellFounded closure)

-- The fixpoint that finishes ordinary tables hands a cycle through
-- negation to the same model when the program was not routed in advance.
prop_unrouted :: Property
prop_unrouted = unit $ do
  let source = "p <- not q.\nq <- not p.\ns <- not t.\nt <- 1 = 2.\nmove a b.\nmove b a.\nmove b c.\nmove c d.\nwin X <- move X Y, not (win Y)."
  program <- evalEither (loadProgramText source)
  forM_ [("p", [True]), ("s", [False]), ("win X", [False, True, True])] $ \(text, expected) -> do
    query <- evalEither (parseQuery (text ++ "?"))
    let environment = (Reference.mkEnv program) {Reference.envUnstratified = False}
        found = [Reference.ssUndefined state | Reference.Found state <-
          Reference.solveGoals environment Reference.maxResolutionDepth (Reference.initialState (queryNVars query)) (queryGoals query)]
    annotate text
    sort found === expected

-- An independent model: the alternating fixpoint over ground rules.
type Rule = (Int, [(Bool, Int)])

model :: [Rule] -> (Set.Set Int, Set.Set Int)
model rules = go Set.empty
  where
    gamma against = grow Set.empty
      where
        grow known =
          let next = Set.fromList [h | (h, body) <- rules, all (\(positive, a) -> if positive then Set.member a known else Set.notMember a against) body]
           in if next == known then known else grow next
    go true =
      let possible = gamma true
          true' = gamma possible
       in if true' == true then (true, possible) else go true'

genRules :: Gen (Int, [Rule])
genRules = do
  n <- Gen.int (Range.linear 2 6)
  rules <- Gen.list (Range.linear 1 (2 * n)) $ do
    h <- Gen.int (Range.constant 0 (n - 1))
    body <- Gen.list (Range.linear 0 3) ((,) <$> Gen.bool <*> Gen.int (Range.constant 0 (n - 1)))
    pure (h, body)
  pure (n, rules)

prop_model :: Property
prop_model = withTests 150 . property $ do
  (n, rules) <- forAll genRules
  let atom i = "a" ++ show i
      clause (h, []) = atom h ++ " <- 1 = 1."
      clause (h, body) = atom h ++ " <- " ++ commas [if positive then atom a else "not " ++ atom a | (positive, a) <- body] ++ "."
      commas = foldr1 (\a b -> a ++ ", " ++ b)
      source = unlines ([atom i ++ " <- 1 = 2." | i <- [0 .. n - 1], all ((/= i) . fst) rules] ++ map clause rules)
      (true, possible) = model rules
  forM_ [0 .. n - 1] $ \i -> do
    result <- answers source (atom i ++ "?")
    let got
          | "true." `elem` result = "true."
          | "undefined." `elem` result = "undefined."
          | otherwise = concat result
        expected
          | Set.member i true = "true."
          | Set.member i possible = "undefined."
          | otherwise = "false."
    got === expected

wellFoundedGroup :: Group
wellFoundedGroup =
  Group "well-founded"
    [ ("undefined goals", prop_undefined),
      ("win game", prop_win_game),
      ("routing", prop_routing),
      ("unrouted cycle", prop_unrouted),
      ("agrees with the alternating fixpoint", prop_model)
    ]
