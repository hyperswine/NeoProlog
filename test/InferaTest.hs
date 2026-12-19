{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}

module InferaTest (inferaGroup) where

import Data.List (isInfixOf, isPrefixOf, sort, minimumBy)
import Data.Ord (comparing)
import qualified Control.Exception as CE
import qualified Data.Map.Strict as Map
import Hedgehog hiding (Var)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Infera
import System.Directory (getTemporaryDirectory)
import System.FilePath ((</>))
import System.Timeout (timeout)

-- ---------------------------------------------------------------------------
-- Helpers
-- ---------------------------------------------------------------------------

unit :: PropertyT IO () -> Property
unit = withTests 1 . property

-- Run a query against program text; answers rendered as strings.
run :: String -> String -> [String]
run prog q = case runInfera prog q of
  Left err -> ["PARSE ERROR: " ++ err]
  Right xs -> xs

assertAnswers :: String -> String -> [String] -> PropertyT IO ()
assertAnswers prog q expected = do
  annotate q
  run prog q === expected

assertFirst :: String -> String -> String -> PropertyT IO ()
assertFirst prog q expected = do
  annotate q
  case run prog q of
    (x : _) -> x === expected
    [] -> failure

assertErrorContains :: String -> String -> String -> PropertyT IO ()
assertErrorContains prog q needle = do
  annotate q
  case run prog q of
    (x : _) -> do
      annotate x
      assert ("Error:" `isPrefixOf` x && needle `isInfixOf` x)
    [] -> failure

loadOrFail :: String -> PropertyT IO Program
loadOrFail src = case loadProgramText src of
  Left err -> annotate err >> failure
  Right p -> pure p

predOrFail :: Program -> PredKey -> PropertyT IO Pred
predOrFail prog k = case lookupPred k prog of
  Nothing -> annotate ("missing predicate " ++ show k) >> failure
  Just p -> pure p

-- ---------------------------------------------------------------------------
-- Programs used by several tests
-- ---------------------------------------------------------------------------

listsProg :: String
listsProg =
  unlines
    [ "append [] L L.",
      "append [H | T] L [H | R] <- append T L R.",
      "member X [X | _].",
      "member X [_ | T] <- member X T.",
      "length [] 0.",
      "length [_ | T] N <- length T N1, N is N1 + 1.",
      "reverse [] [].",
      "reverse [H | T] R <- reverse T RT, append RT [H] R."
    ]

factProg :: String
factProg =
  unlines
    [ "factorial 0 1.",
      "factorial N R <- N > 0, R = R2 * N, factorial (N - 1) R2."
    ]

evalFactProg :: String
evalFactProg =
  unlines
    [ "factorial 0 1.",
      "factorial N R <- N > 0, factorial (N - 1) R2, R is R2 * N."
    ]

derivProg :: String
derivProg =
  unlines
    [ "d X X 1.",
      "d C X 0 <- is_num C.",
      "d (plus U V) X (plus DU DV) <- d U X DU, d V X DV.",
      "d (mul U V) X (plus (mul DU V) (mul U DV)) <- d U X DU, d V X DV."
    ]

colorsProg :: String
colorsProg = unlines ["color red.", "color green.", "color blue."]

genAtomName :: Gen String
genAtomName = do
  c <- Gen.element ['a' .. 'z']
  cs <- Gen.list (Range.linear 0 8) (Gen.element (['a' .. 'z'] ++ ['0' .. '9'] ++ "_"))
  pure (c : cs)

genSmallInt :: Gen Integer
genSmallInt = Gen.integral (Range.linear 0 50)

-- ---------------------------------------------------------------------------
-- Parser
-- ---------------------------------------------------------------------------

prop_parse_atom :: Property
prop_parse_atom = property $ do
  name <- forAll genAtomName
  case parseTerm name of
    Right (Atom a) | name `notElem` ["is", "in"] -> a === name
    Right _ -> success
    Left err -> annotate err >> failure

prop_parse_int :: Property
prop_parse_int = property $ do
  n <- forAll (Gen.integral (Range.linear (-9999) 9999))
  case parseTerm (show n) of
    Right (IntLit m) -> m === n
    _ -> failure

prop_parse_var_is_numbered :: Property
prop_parse_var_is_numbered = unit $ do
  parseTerm "X" === Right (Var 0)
  parseTerm "foo X Y X" === Right (Compound "foo" [Var 0, Var 1, Var 0])
  -- anonymous variables are all distinct
  parseTerm "foo _ _" === Right (Compound "foo" [Var 0, Var 1])

prop_parse_list_is_cons :: Property
prop_parse_list_is_cons = unit $ do
  parseTerm "[1, 2]" === Right (cons (IntLit 1) (cons (IntLit 2) nil))
  parseTerm "[1 | T]" === Right (cons (IntLit 1) (Var 0))
  parseTerm "1 :: T" === Right (cons (IntLit 1) (Var 0))
  parseTerm "[]" === Right nil

prop_parse_arith :: Property
prop_parse_arith = property $ do
  a <- forAll genSmallInt
  b <- forAll genSmallInt
  c <- forAll genSmallInt
  parseTerm (show a ++ " + " ++ show b ++ " * " ++ show c)
    === Right (Compound "plus" [IntLit a, Compound "mul" [IntLit b, IntLit c]])

prop_parse_operators :: Property
prop_parse_operators = unit $ do
  parseTerm "1 >= 2" === Right (Compound "gte" [IntLit 1, IntLit 2])
  parseTerm "1 <= 2" === Right (Compound "lte" [IntLit 1, IntLit 2])
  parseTerm "X = 2" === Right (Compound "unify" [Var 0, IntLit 2])
  parseTerm "X #= 2" === Right (Compound "int_eq" [Var 0, IntLit 2])
  parseTerm "X #!= 2" === Right (Compound "fd_ne" [Var 0, IntLit 2])
  parseTerm "X in 1..9" === Right (Compound "in" [Var 0, Compound "range" [IntLit 1, IntLit 9]])
  parseTerm "(a -> b ; c)" === Right (Compound ";" [Compound "->" [Atom "a", Atom "b"], Atom "c"])

prop_parse_declaration :: Property
prop_parse_declaration = unit $ do
  parseFile "mypred : semidet (int: <=) (int: <=>) (str: =>)."
    === Right
      [ TLDecl
          ( Decl
              "mypred"
              (Just Semidet)
              []
              [ArgSpec SInt ModeIn, ArgSpec SInt ModeInOut, ArgSpec SStr ModeOut]
          )
      ]
  parseFile "fib : det notable (list int: <=) =>."
    === Right [TLDecl (Decl "fib" (Just Det) [FlagNoTable] [ArgSpec (SList SInt) ModeIn, ArgSpec SAny ModeOut])]
  parseFile "gen : notable." === Right [TLDecl (Decl "gen" Nothing [FlagNoTable] [])]

prop_parse_hash_comment :: Property
prop_parse_hash_comment = unit $ do
  parseFile "# a comment\nfoo 1. # trailing\n" === Right [TLClause (Clause (Compound "foo" [IntLit 1]) [] 0)]
  case parseFile "p X <- X #= 1 + 2." of
    Right [TLClause (Clause _ [Compound "int_eq" _] _)] -> success
    other -> annotateShow other >> failure

prop_parse_nocrash :: Property
prop_parse_nocrash = property $ do
  src <- forAll (Gen.string (Range.linear 0 40) Gen.unicode)
  _ <- evalIO (CE.evaluate (length (show (parseTerm src))))
  success

prop_show_roundtrip :: Property
prop_show_roundtrip = unit $ do
  show (cons (IntLit 1) (cons (Atom "a") nil)) === "[1, a]"
  show (Compound "plus" [IntLit 1, Compound "mul" [IntLit 2, IntLit 3]]) === "1 + 2 * 3"
  show (Compound "mul" [Compound "plus" [IntLit 1, IntLit 2], IntLit 3]) === "(1 + 2) * 3"
  show (Compound "f" [Compound "g" [IntLit 1], Atom "b"]) === "f (g 1) b"

-- ---------------------------------------------------------------------------
-- Unification
-- ---------------------------------------------------------------------------

prop_unify_atoms :: Property
prop_unify_atoms = property $ do
  a <- forAll genAtomName
  b <- forAll genAtomName
  let r = unifyPlain emptySubst (Atom a) (Atom b)
  if a == b then r /== Nothing else r === Nothing

prop_unify_var_binds :: Property
prop_unify_var_binds = property $ do
  n <- forAll genSmallInt
  case unifyPlain emptySubst (Var 0) (IntLit n) of
    Just s -> deepWalk s (Var 0) === IntLit n
    Nothing -> failure

prop_unify_occurs_check :: Property
prop_unify_occurs_check = unit $ do
  unifyPlain emptySubst (Var 0) (Compound "f" [Var 0]) === Nothing

prop_unify_compound :: Property
prop_unify_compound = property $ do
  f <- forAll genAtomName
  a <- forAll genSmallInt
  case unifyPlain emptySubst (Compound f [Var 0, IntLit a]) (Compound f [IntLit a, Var 1]) of
    Just s -> do
      deepWalk s (Var 0) === IntLit a
      deepWalk s (Var 1) === IntLit a
    Nothing -> failure

prop_unify_prefers_older_variable :: Property
prop_unify_prefers_older_variable = unit $ do
  case unify emptySubst (Var 0) (Var 5) of
    Just (s, _) -> walk s (Var 5) === Var 0
    Nothing -> failure

-- ---------------------------------------------------------------------------
-- Core engine behaviour
-- ---------------------------------------------------------------------------

prop_engine_lists :: Property
prop_engine_lists = unit $ do
  assertAnswers listsProg "append [1, 2] [3] R?" ["R = [1, 2, 3]"]
  assertAnswers listsProg "append X Y [1, 2]?" ["X = [], Y = [1, 2]", "X = [1], Y = [2]", "X = [1, 2], Y = []"]
  assertAnswers listsProg "member X [a, b]?" ["X = a", "X = b"]
  assertAnswers listsProg "length [a, b, c] N?" ["N = 3"]
  assertAnswers listsProg "reverse [1, 2, 3] R?" ["R = [3, 2, 1]"]
  assertAnswers listsProg "member z [a, b]?" ["false."]

prop_engine_arith_in_heads :: Property
prop_engine_arith_in_heads = unit $ do
  -- factProg builds its result with `=`, so the product is data.
  assertAnswers factProg "factorial 5 R?" ["R = 1 * 1 * 2 * 3 * 4 * 5"]
  assertAnswers evalFactProg "factorial 5 R?" ["R = 120"]
  assertAnswers "" "X is 2 + 3 * 4?" ["X = 14"]
  assertAnswers "" "X is 7 / 2?" ["X = 3"]
  assertAnswers "" "X is 7.0 / 2?" ["X = 3.5"]
  assertAnswers "" "3 > 2, 2 >= 2, 1 < 2, 2 <= 2?" ["true."]
  assertErrorContains "" "X is Y + 1?" "not sufficiently instantiated"
  assertErrorContains "" "X is 1 / 0?" "division by zero"
  -- NaN is an arithmetic error; infinities are numbers.
  assertErrorContains "" "I is 10.0 ^ 400, X is I - I?" "not a number"
  assertErrorContains "" "I is 10.0 ^ 400, X is 0 * I?" "not a number"
  assertErrorContains "" "X is (0 - 8.0) ^ 0.5?" "not a number"
  assertErrorContains "" "I is 10.0 ^ 400, I - I > 0?" "not a number"
  assertAnswers "" "I is 10.0 ^ 400, X is 0 - I?" ["I = Infinity, X = -Infinity"]

-- Ground arithmetic is evaluated only in arguments the callee expects to be
-- numeric (docs/2026-11-15-GENERAL-PURPOSE.md, Step 0); elsewhere it is data.
prop_engine_arith_as_data :: Property
prop_engine_arith_as_data = unit $ do
  assertAnswers evalFactProg "factorial (2 + 3) R?" ["R = 120"]
  assertAnswers evalFactProg "E = 5 - 1, factorial E R?" ["E = 5 - 1, R = 24"]
  assertAnswers evalFactProg "call factorial (1 + 2) R?" ["R = 6"]
  assertAnswers "" "X = 1 + 2?" ["X = 1 + 2"]
  assertAnswers "" "X = plus 1 2, Y is X?" ["X = 1 + 2, Y = 3"]
  assertAnswers "" "text (wr (1 + 2)) S?" ["S = \"1 + 2\""]
  assertAnswers derivProg "d (plus 1 2) x D?" ["D = 0 + 0"]
  assertAnswers derivProg "d (plus x 2) x D?" ["D = 1 + 0"]
  assertAnswers derivProg "d (mul x x) x D?" ["D = 1 * x + x * 1"]
  assertAnswers "wrap E (box E).\n" "wrap (1 + 2) W?" ["W = box (1 + 2)"]
  -- A declared numeric argument evaluates; a declared `any` one does not.
  let declared = unlines
        [ "num_in : det (int: <=) (any: =>).",
          "num_in N (got N).",
          "any_in : det (any: <=) (any: =>).",
          "any_in T (got T)."
        ]
  assertAnswers declared "num_in (2 * 3) R?" ["R = got 6"]
  assertAnswers declared "any_in (2 * 3) R?" ["R = got (2 * 3)"]

-- Independent expectations are constructed from generated source values,
-- rather than from another execution of the toolkit.
prop_term_toolkit_generated :: Property
prop_term_toolkit_generated = withTests 200 . property $ do
  xs <- forAll (Gen.list (Range.linear 1 12) (Gen.int (Range.linear (-100) 100)))
  let term = "node " ++ unwords (map (\x -> "(" ++ show x ++ ")") xs)
      list ys = "[" ++ concat (zipWith (++) ("":repeat ", ") ys) ++ "]"
      sourceList = list (map show xs)
      repr = "[node," ++ drop 1 sourceList
      n = show (length xs)
  assertAnswers "" ("functor (" ++ term ++ ") node " ++ n ++ "?") ["true."]
  assertAnswers "" ("univ (" ++ term ++ ") " ++ repr ++ "?") ["true."]
  assertAnswers "" ("univ T " ++ repr ++ ", T = (" ++ term ++ "), ground T?")
    ["T = " ++ unwords ("node":map show xs)]
  assertAnswers "" ("findall A (arg I (" ++ term ++ ") A) L?") ["L = " ++ list (map show xs)]
  assertAnswers "" ("functor T node " ++ n ++ ", term_variables T Vs, length Vs " ++ n ++ ", T = (" ++ term ++ ")?")
    ["T = " ++ unwords ("node":map show xs) ++ ", Vs = " ++ sourceList]
  let copyProbe = "probe <- copy_term (node X X Y) (node A B C), A = 17, B = 17, var X, var Y, var C, compare lt X C, term_variables (node X Y X) [X,Y]."
  assertAnswers copyProbe "probe?" ["true."]
  let facts = unlines ["p (" ++ show x ++ ")." | x <- xs]
  assertAnswers facts "findall X (clause (p X) true) L?" ["L = " ++ sourceList]
  assertAnswers "" ("compare eq (" ++ term ++ ") (" ++ term ++ ")?") ["true."]
  let a = head xs
      o = if a < 0 then "lt" else if a == 0 then "eq" else "gt"
  assertAnswers "" ("compare " ++ o ++ " (" ++ show a ++ ") 0?") ["true."]

prop_term_toolkit_edges :: Property
prop_term_toolkit_edges = unit $ do
  assertAnswers "" "functor (1 + 2) plus 2, univ (1 + 2) [plus,1,2]?" ["true."]
  assertAnswers "" "findall N (arg N (box a b c) b) Ns?" ["Ns = [2]"]
  assertAnswers "" "arg 2 (box a b) a?" ["false."]
  assertAnswers "" "copy_term (box X X) (box A B), A = 7, B = 7, var X, term_variables (box X X) [X]?" ["A = 7, B = 7"]
  assertAnswers "" "compare eq X X, compare lt 100000000000000000000 0.0, compare lt a \"a\", compare lt (z a) (a b c)?" ["true."]
  assertAnswers "" "functor (box a) other 1?" ["false."]
  mapM_ (\q -> assertErrorContains "" q "term toolkit request")
    ["functor [] N A?", "functor atom N A?", "functor T box 0?",
     "functor T box (-1)?", "functor T 7 2?", "functor T box N?",
     "arg 0 (box a) X?", "arg 2 (box a) X?", "arg 1 [] X?",
     "univ T []?", "univ T [box]?", "univ T [box | X]?", "univ [] L?"]
  assertAnswers "" "X in 1..2, once (arg N (node 1 a) X)?" ["X = 1, N = 1"]
  assertAnswers "p 1.\np a." "X in 1..2, once (clause (p X) B)?" ["X = 1, B = true"]
  let prog = "<- notable.\np a.\np b <- q b.\nq b.\n"
  assertAnswers prog "findall X (clause (p X) true) L?" ["L = [a]"]
  assertAnswers prog "findall X (clause (p X) B, (B = true ; B != true, call B)) L?" ["L = [a, b]"]
  assertAnswers prog "clause (is X Y) B?" ["false."]
  assertAnswers prog "findall X (clause (p X) B, (B = true ; B != true, call B)) A, findall X (clause (p X) B, (B = true ; B != true, call B)) C?" ["A = [a, b], C = [a, b]"]

-- Hook timing, persistence and table fallback are semantic boundaries, not
-- just tests of the attribute map operations.
prop_attributes_boundaries :: Property
prop_attributes_boundaries = unit $ do
  let source = unlines
        [ "<- import \"std/coroutine\".",
          "head a b.",
          "ready.attr_unify_hook Expected Other <- Expected = b, Other = a.",
          "p : table.", "p a.", "p b." ]
  assertAnswers source "put_attr X ready Y, head X Y?" ["X = a, Y = b"]
  assertAnswers source "findall [X,Y] (coroutine.freeze X (is Y 1), p X) Answers?" ["Answers = [[a, 1], [b, 1]]"]
  prog <- loadOrFail source
  query <- either (\e -> annotate e >> failure) pure (parseQuery "coroutine.freeze X (is Y 1), p X?")
  let stream = solveQuery prog query
      answers = [showAnswer (projectAnswer query st) | Found st <- stream]
  take 1 answers === ["X = a, Y = 1"]
  drop 1 answers === ["X = b, Y = 1"]
  take 1 answers === ["X = a, Y = 1"]

prop_engine_cut :: Property
prop_engine_cut = unit $ do
  let prog =
        unlines
          [ "q 1.",
            "q 2.",
            "q 3.",
            "first : unsafe.",
            "s : unsafe.",
            "max3 : unsafe.",
            "first X <- q X, !.",
            "first 0.",
            "s X <- q X, X > 5, !.",
            "s none.",
            "max3 A B A <- A >= B, !.",
            "max3 _ B B."
          ]
  assertAnswers prog "first X?" ["X = 1"]
  assertAnswers prog "s X?" ["X = none"]
  assertAnswers prog "max3 3 9 M?" ["M = 9"]
  assertAnswers prog "max3 9 3 M?" ["M = 9"]
  -- cut at the top level of a query
  assertAnswers prog "q X, !?" ["X = 1"]
  -- cut inside call/1 is local to the call
  assertAnswers prog "call (q X, !), q Y?" ["X = 1, Y = 1", "X = 1, Y = 2", "X = 1, Y = 3"]

prop_engine_control :: Property
prop_engine_control = unit $ do
  let prog = unlines ["sign N S <- (N > 0 -> S = pos ; N < 0 -> S = neg ; S = zero).", "q 1.", "q 2."]
  assertAnswers prog "sign 5 S?" ["S = pos"]
  assertAnswers prog "sign -5 S?" ["S = neg"]
  assertAnswers prog "sign 0 S?" ["S = zero"]
  assertAnswers prog "(q X ; X = 9)?" ["X = 1", "X = 2", "X = 9"]
  assertAnswers prog "not (q 3)?" ["true."]
  assertAnswers prog "not (q 1)?" ["false."]
  assertAnswers prog "once (q X)?" ["X = 1"]
  assertAnswers prog "findall X (q X) L?" ["L = [1, 2]"]
  assertAnswers prog "forall (q X) (X > 0)?" ["true."]
  assertAnswers prog "forall (q X) (X > 1)?" ["false."]
  assertErrorContains prog "nope 1?" "unknown predicate: nope/1"

prop_engine_disequality :: Property
prop_engine_disequality = unit $ do
  assertAnswers colorsProg "color X, X != red?" ["X = green", "X = blue"]
  assertAnswers "" "X != Y, X = 1, Y = 1?" ["false."]
  assertAnswers "" "X != Y, X = 1, Y = 2?" ["X = 1, Y = 2"]
  assertAnswers "" "X != 1?" ["X != 1"]

prop_engine_dcg :: Property
prop_engine_dcg = unit $ do
  let prog =
        unlines
          [ "greeting -> [hello], name.",
            "name -> [world].",
            "name -> [infera].",
            "ab -> [a], ab, [b].",
            "ab -> []."
          ]
  assertAnswers prog "phrase greeting [hello, world]?" ["true."]
  assertAnswers prog "greeting L []?" ["L = [hello, world]", "L = [hello, infera]"]
  assertAnswers prog "phrase ab [a, a, b, b]?" ["true."]
  assertAnswers prog "phrase ab [a, b, b]?" ["false."]

prop_engine_output :: Property
prop_engine_output = unit $ do
  -- 3.0: output is an io effect; text gives a grammar's text purely.
  assertAnswers "" "text (wr hello) S?" ["S = \"hello\""]
  assertAnswers "" "text (wr \"str\") S?" ["S = \"str\""]
  assertAnswers "ab -> \"a\", (\"b\" ; \"c\")." "text ab \"ac\"?" ["true."]
  -- removed names are check errors, and faults when a query reaches them
  removed <- evalIO (checkSource "w.infera" "p X <- writeln X." [])
  assert (any (\d -> diagnosticCode d == "removed-name" && "writeln/1 was removed" `isInfixOf` diagnosticMessage d) removed)
  assertErrorContains "p X <- writeln X." "p 1?" "writeln/1 was removed"
  -- note writes to stderr and is allowed in pure code
  assertAnswers "p X <- note X, X > 0." "p 3?" ["true."]

prop_engine_strings :: Property
prop_engine_strings = unit $ do
  assertAnswers "" "str_concat \"ab\" \"cd\" S?" ["S = \"abcd\""]
  assertAnswers "" "str_concat A B \"ab\"?" ["A = \"\", B = \"ab\"", "A = \"a\", B = \"b\"", "A = \"ab\", B = \"\""]
  assertAnswers "" "str_length \"abc\" N?" ["N = 3"]
  assertAnswers "" "str_chars \"ab\" L?" ["L = ['a', 'b']"]
  assertAnswers "" "str_num \"42\" N?" ["N = 42"]
  assertAnswers "" "is_list [1], is_int 3, is_str \"s\", var X, nonvar 1?" ["true."]

prop_engine_depth_limit :: Property
prop_engine_depth_limit = unit $ do
  -- Eligible tail calls deliberately have no artificial nesting bound at the
  -- query facade. Explicit-fuel clients still observe incomplete execution.
  program <- evalEither (loadProgramText "loop : notable.\nloop X <- loop X.")
  query <- evalEither (parseQuery "loop 1?")
  let summary = summarizeSearch query (solveGoals (mkEnv program) 8
        (initialState (queryNVars query)) (queryGoals query))
  summaryAnswers summary === []
  summaryErrors summary === []
  assert (summaryExhausted summary)

-- ---------------------------------------------------------------------------
-- Declarations: modes, sorts, determinism
-- ---------------------------------------------------------------------------

declProg :: String
declProg =
  unlines
    [ "fact : det (int: <=) (int: =>).",
      "fact 0 1.",
      "fact N R <- N > 0, N1 is N - 1, fact N1 R1, R is N * R1.",
      "len : semidet (list any: <=) (int: =>).",
      "len [] 0.",
      "len [_ | T] N <- len T N1, N is N1 + 1.",
      "must_one : det (any: <=).",
      "must_one a.",
      "many : multi (any: =>).",
      "many 1.",
      "many 2.",
      "pick : semidet (atom: =>).",
      "pick red.",
      "pick green.",
      "bad_out : det (any: =>).",
      "bad_out _.",
      "greet : det (str: <=) (str: =>).",
      "greet N G <- str_concat \"hi \" N G."
    ]

prop_decl_modes_and_sorts :: Property
prop_decl_modes_and_sorts = unit $ do
  assertAnswers declProg "fact 5 R?" ["R = 120"]
  assertAnswers declProg "len [a, b] N?" ["N = 2"]
  assertErrorContains declProg "fact X 5?" "mode error: argument 1 of fact/2"
  assertErrorContains declProg "fact a R?" "sort error: argument 1 of fact/2 must be int"
  assertErrorContains declProg "len \"abc\" N?" "sort error: argument 1 of len/2 must be list any"
  assertErrorContains declProg "fact 3 x?" "sort error: argument 2 of fact/2 must be int"
  assertErrorContains declProg "bad_out X?" "declared output (=>) but is not ground"
  assertAnswers declProg "greet \"bob\" G?" ["G = \"hi bob\""]
  assertErrorContains declProg "greet 3 G?" "must be str"

prop_decl_determinism :: Property
prop_decl_determinism = unit $ do
  assertErrorContains declProg "must_one b?" "declared det but failed"
  assertAnswers declProg "many X?" ["X = 1", "X = 2"]
  -- semidet commits to the first solution
  assertAnswers declProg "pick C?" ["C = red"]
  let noMulti = "m : multi (any: =>).\nm 1 <- fail."
  assertErrorContains noMulti "m X?" "declared multi but failed"

prop_decl_multiple_modes :: Property
prop_decl_multiple_modes = unit $ do
  let prog =
        unlines
          [ "plus2 : unsafe.",
            "plus2 : det (int: <=) (int: =>).",
            "plus2 : det (int: =>) (int: <=).",
            "plus2 X Y <- nonvar X, !, Y is X + 2.",
            "plus2 X Y <- X is Y - 2."
          ]
  assertAnswers prog "plus2 1 Y?" ["Y = 3"]
  assertAnswers prog "plus2 X 5?" ["X = 3"]
  assertErrorContains prog "plus2 X Y?" "mode error"

-- ---------------------------------------------------------------------------
-- Inference
-- ---------------------------------------------------------------------------

prop_infer_signatures :: Property
prop_infer_signatures = unit $ do
  prog <- loadOrFail (listsProg ++ factProg)
  len <- predOrFail prog ("length", 2)
  let sig = predInferred len
  sigDet sig === Semidet
  sigSwitch sig === [0]
  map argSort (sigArgs sig) === [SList SAny, SNum]
  map argMode (sigArgs sig) === [ModeInOut, ModeOut]
  app <- predOrFail prog ("append", 3)
  sigDet (predInferred app) === Semidet
  sigSwitch (predInferred app) === [0]
  mem <- predOrFail prog ("member", 2)
  sigDet (predInferred mem) === Nondet
  fact <- predOrFail prog ("factorial", 2)
  sigDet (predInferred fact) === Semidet
  map argMode (sigArgs (predInferred fact)) === [ModeIn, ModeOut]

prop_infer_guards :: Property
prop_infer_guards = unit $ do
  prog <-
    loadOrFail $
      unlines
        [ "max2 A B A <- A >= B.",
          "max2 A B B <- B > A.",
          "zflag 0 1.",
          "zflag V 0 <- V != 0.",
          "fib 0 0.",
          "fib 1 1.",
          "fib N F <- N > 1, N1 is N - 1, N2 is N - 2, fib N1 F1, fib N2 F2, F is F1 + F2.",
          "between Lo Hi Lo <- Lo <= Hi.",
          "between Lo Hi X <- Lo < Hi, Lo1 is Lo + 1, between Lo1 Hi X."
        ]
  let det k = sigDet . predInferred <$> predOrFail prog k
  det ("max2", 3) >>= (=== Semidet)
  det ("zflag", 2) >>= (=== Semidet)
  det ("fib", 2) >>= (=== Semidet)
  det ("between", 3) >>= (=== Nondet)
  zf <- predOrFail prog ("zflag", 2)
  -- != guards only exclude when the argument is ground
  sigSwitch (predInferred zf) === [0]

-- The inferred semidet commit must never lose solutions.
prop_infer_commit_is_sound :: Property
prop_infer_commit_is_sound = unit $ do
  -- partial list: length is genuinely nondeterministic here (a generator,
  -- so it must not be tabled)
  assertFirst listsProg "length [a | T] N?" "T = [], N = 1"
  assertAnswers "zflag 0 1.\nzflag V 0 <- V != 0." "zflag V Z?" ["V = 0, Z = 1", "Z = 0, V != 0"]

-- Conservative stdlib summaries, including the grounding conditions required
-- for pruning. Input hints may overestimate prerequisites of relational calls.
prop_infer_stdlib_golden :: Property
prop_infer_stdlib_golden = unit $ do
  res <- evalIO (loadFile "test/fixtures/legacy-stdlib.infera")
  prog <- case res of
    Left err -> annotate err >> failure
    Right (p, _) -> pure p
  let render p = showSignature (fst (predKey p)) (predInferred p) ++ " " ++ show (sigSwitch (predInferred p))
      actual = Map.fromList [(showPredKey (predKey p), render p) | p <- programPreds prog]
      expected =
        [ ("abs1/2", "abs1 : semidet (num: <=) (num: =>). [0]"),
          ("add3/3", "add3 : semidet (num: <=) (num: <=) (num: =>). []"),
          ("append/3", "append : semidet (list any: <=>) (any: <=>) (list any: <=>). [0]"),
          ("between/3", "between : nondet (num: <=) (num: <=) (num: =>). []"),
          ("drop/3", "drop : semidet (list any: <=>) (num: <=) (any: <=>). [1]"),
          ("foldl/4", "foldl : nondet (any: <=>) (list any: <=>) (any: <=>) (any: <=>). []"),
          ("gcd/3", "gcd : semidet (num: <=) (num: <=) (num: =>). [1]"),
          ("include/3", "include : nondet (any: <=>) (list any: <=>) (list any: <=>). []"),
          ("insert_sorted/3", "insert_sorted : semidet (num: <=) (list num: <=) (list num: =>). [1,0]"),
          ("isort/2", "isort : semidet (list num: <=) (list num: =>). [0]"),
          ("last/2", "last : nondet (list any: <=>) (any: <=>). []"),
          ("length/2", "length : semidet (list any: <=>) (num: =>). [0]"),
          ("maplist/2", "maplist : nondet (any: <=>) (list any: <=>). []"),
          ("maplist/3", "maplist : nondet (any: <=>) (list any: <=>) (list any: <=>). []"),
          ("max2/3", "max2 : semidet (num: <=) (num: <=) (num: =>). [0,1]"),
          ("max_list/2", "max_list : nondet (list num: <=) (num: =>). []"),
          ("member/2", "member : nondet (any: <=>) (list any: <=>). []"),
          ("merge_sorted/3", "merge_sorted : nondet (list num: <=) (list num: <=) (list num: =>). []"),
          ("min2/3", "min2 : semidet (num: <=) (num: <=) (num: =>). [0,1]"),
          ("msort/2", "msort : nondet (list any: <=>) (list num: <=>). []"),
          ("no_attack/3", "no_attack : semidet (num: <=) (list num: <=) (num: <=). [1]"),
          ("nth/3", "nth : semidet (list any: <=>) (num: <=) (any: <=>). [1]"),
          ("numlist/3", "numlist : semidet (num: <=) (num: <=) (list num: =>). [2]"),
          ("permutation/2", "permutation : nondet (list any: <=>) (list any: <=>). []"),
          ("queens/2", "queens : nondet (num: <=) (list num: <=). []"),
          ("reverse/2", "reverse : semidet (list any: <=>) (list any: <=>). [0]"),
          ("safe_queens/1", "safe_queens : semidet (list num: <=). [0]"),
          ("select_elem/3", "select_elem : nondet (any: <=>) (list any: <=>) (list any: <=>). []"),
          ("split/3", "split : semidet (list any: <=>) (list any: <=>) (list any: <=>). [0]"),
          ("sum_list/2", "sum_list : semidet (list num: <=) (num: =>). [0]"),
          ("take/3", "take : nondet (list any: <=>) (num: <=) (list any: <=>). []"),
          ("zip/3", "zip : semidet (list any: <=>) (list any: <=>) (list any: <=>). [0]")
        ]
  mapM_ (\(k, line) -> do annotate k; Map.lookup k actual === Just line) expected

-- Guard exclusivity must not be fooled by variables that are bound through
-- different aliased head positions in the two clauses.
prop_infer_alias_guard_is_sound :: Property
prop_infer_alias_guard_is_sound = unit $ do
  let prog = unlines ["p H _ H _ <- H > 0.", "p H _ _ H <- H <= 0."]
  prog' <- loadOrFail prog
  p <- predOrFail prog' ("p", 4)
  -- exclusive only once the shared head position is ground
  sigDet (predInferred p) === Semidet
  sigSwitch (predInferred p) === [0]
  assertAnswers prog "p U a 7 -1?" ["U = 7", "U = -1"]
  assertAnswers prog "p 7 a X Y?" ["X = 7"]
  -- aliased outputs and shared-path guards are still recognised
  prog2 <- loadOrFail (unlines ["max2 A B A <- A >= B.", "max2 A B B <- B > A.", "ins X [H | T] [X, H | T] <- X <= H.", "ins X [H | T] [H | R] <- X > H, ins X T R.", "ins X [] [X]."])
  m <- predOrFail prog2 ("max2", 3)
  map argMode (sigArgs (predInferred m)) === [ModeIn, ModeIn, ModeOut]
  i <- predOrFail prog2 ("ins", 3)
  sigDet (predInferred i) === Semidet
  sigSwitch (predInferred i) === [0, 1]

-- ---------------------------------------------------------------------------
-- Effects: the unsafe gate, pure DCG output, dynamic facts
-- ---------------------------------------------------------------------------

prop_effects_require_unsafe :: Property
prop_effects_require_unsafe = unit $ do
  let bad = "seen : dynamic.\nlog X <- assert (seen X)."
  case loadProgramText bad of
    Left err -> assert ("unsafe-call" `isInfixOf` err && "log : unsafe" `isInfixOf` err)
    Right _ -> failure
  -- effects propagate: calling an unsafe predicate needs unsafe too
  case loadProgramText "seen : dynamic.\nlog : unsafe.\nlog X <- assert (seen X).\np X <- log X." of
    Left err -> assert ("p/1 is not declared unsafe" `isInfixOf` err)
    Right _ -> failure
  -- cut is an effect; if-then-else is not
  case loadProgramText "first X <- member X [a, b], !.\nmember X [X | _].\nmember X [_ | T] <- member X T." of
    Left err -> assert ("cut" `isInfixOf` err)
    Right _ -> failure
  assertAnswers "sign N S <- (N > 0 -> S = pos ; S = other)." "sign 1 S?" ["S = pos"]
  -- declared unsafe predicates may do anything; queries are entry points
  assertAnswers "seen : dynamic.\nlog : unsafe.\nlog X <- assert (seen X)." "log hi, seen X?" ["X = hi"]
  assertAnswers "seen : dynamic." "assert (seen 1), seen X?" ["X = 1"]
  -- the checker reports the same thing with a position
  ds <- evalIO (checkSource "gate.infera" bad [])
  map diagnosticCode ds === ["unsafe-call"]

prop_dcg_output :: Property
prop_dcg_output = unit $ do
  let prog =
        unlines
          [ "greeting Name -> \"Hello, \", wr Name, \"!\", nl.",
            "row N S -> padr N 6, padl S 4, nl.",
            "table [] -> [].",
            "table [r N S | Rs] -> row N S, table Rs.",
            "report X -> fmt \"x=~d (~w) ~s~n\" [X, foo X, \"ok\"].",
            "parse_greeting Name -> \"Hello, \", seq Cs, \"!\", nl, { str_chars S Cs, str_atom S Name }."
          ]
  assertAnswers prog "text (greeting world) S?" ["S = \"Hello, world!\\n\""]
  assertAnswers prog "text (table [r alice 3, r bob 12]) S?" ["S = \"alice    3\\nbob     12\\n\""]
  assertAnswers prog "text (report 7) S?" ["S = \"x=7 (foo 7) ok\\n\""]
  assertAnswers prog "phrase (parse_greeting X) \"Hello, bob!\\n\"?" ["X = bob"]
  assertAnswers "" "phrase (seq Xs) \"abc\"?" ["Xs = ['a', 'b', 'c']"]
  assertAnswers "" "seq [X] [a, b] R?" ["X = a, R = [b]"]
  assertAnswers "" "term_str (f a 1) S?" ["S = \"f a 1\""]
  assertAnswers "" "'a' < 'b', \"ab\" < \"b\", char_code 'A' N?" ["N = 65"]
  assertErrorContains "" "text (fmt \"~d\" [a]) S?" "integer for ~d"

prop_dynamic_facts :: Property
prop_dynamic_facts = unit $ do
  let prog =
        unlines
          [ "seen : dynamic.",
            "visit : unsafe.",
            "visit X <- assert (seen X).",
            "count N <- findall X (seen X) Xs, length Xs N.",
            "length [] 0.",
            "length [_ | T] N <- length T N1, N is N1 + 1."
          ]
  assertAnswers prog "visit a, visit b, count N, retract (seen a), count M, seen Y?" ["N = 2, M = 1, Y = b"]
  assertAnswers prog "count N?" ["N = 0"]
  assertAnswers prog "visit a, retractall (seen _), count N?" ["N = 0"]
  assertErrorContains prog "assert (other 1)?" "not declared dynamic"
  -- facts are per branch: asserting in a failed branch leaves nothing behind
  assertAnswers prog "(visit a, fail ; true), count N?" ["N = 0"]

prop_read_file :: Property
prop_read_file = unit $ do
  -- 3.0: files are read only by io predicates (general_purpose.py runs them).
  assertErrorContains "peek S <- read_file \"x\" S." "peek S?" "read_file/2 was removed"
  ds <- evalIO (checkSource "f.infera" "rows [] -> [].\ntotal Ns <- phrase_from_file (rows Ns) \"x\"." [])
  assert (any (\d -> diagnosticCode d == "removed-name" && "phrase_from_file/2 was removed" `isInfixOf` diagnosticMessage d) ds)

prop_infer_tabling_defaults :: Property
prop_infer_tabling_defaults = unit $ do
  prog <-
    loadOrFail $
      unlines
        [ "edge a b.",
          "path X Y <- path X Z, edge Z Y.",
          "path X Y <- edge X Y.",
          "seen : dynamic.",
          "noisy : unsafe.",
          "noisy N <- assert (seen N), noisy N.",
          "quiet : notable.",
          "quiet X <- quiet X.",
          "forced : table (any: <=).",
          "forced 1."
        ]
  let tabled k = predIsTabled prog <$> predOrFail prog k
  tabled ("path", 2) >>= (=== True)
  -- structural recursion (list walking) is not tabled by default
  lists <- loadOrFail listsProg
  predIsTabled lists <$> predOrFail lists ("length", 2) >>= (=== False)
  predIsTabled lists <$> predOrFail lists ("append", 3) >>= (=== False)
  fibP <- loadOrFail "fib 0 0.\nfib 1 1.\nfib N F <- N > 1, N1 is N - 1, N2 is N - 2, fib N1 F1, fib N2 F2, F is F1 + F2."
  -- Bounded integer descent is now a proof even when recursion is non-tail.
  predIsTabled fibP <$> predOrFail fibP ("fib", 2) >>= (=== False)
  tabled ("edge", 2) >>= (=== False)
  tabled ("noisy", 1) >>= (=== False)
  tabled ("quiet", 1) >>= (=== False)
  tabled ("forced", 1) >>= (=== True)
  p <- predOrFail prog ("noisy", 1)
  predPure p === False
  predRecursive p === True

-- ---------------------------------------------------------------------------
-- Tabling and indexing
-- ---------------------------------------------------------------------------

prop_tabling_left_recursion :: Property
prop_tabling_left_recursion = unit $ do
  let prog =
        unlines
          [ "edge a b.",
            "edge b c.",
            "edge c a.",
            "edge c d.",
            "path X Y <- path X Z, edge Z Y.",
            "path X Y <- edge X Y."
          ]
  sort (run prog "path a X?") === sort ["X = a", "X = b", "X = c", "X = d"]
  assertAnswers prog "path d X?" ["false."]

prop_tabling_memoises :: Property
prop_tabling_memoises = unit $ do
  let prog =
        unlines
          [ "fib 0 0.",
            "fib 1 1.",
            "fib N F <- N > 1, N1 is N - 1, N2 is N - 2, fib N1 F1, fib N2 F2, F is F1 + F2."
          ]
  assertAnswers prog "fib 40 F?" ["F = 102334155"]

prop_notable_generator_streams :: Property
prop_notable_generator_streams = unit $ do
  let prog = "gen : notable.\ngen 0.\ngen N <- gen M, N is M + 1."
  assertAnswers prog "gen X, X > 3, !?" ["X = 4"]

prop_indexing_candidates :: Property
prop_indexing_candidates = unit $ do
  prog <- loadOrFail (unlines ["f a 1.", "f b 2.", "f X 3 <- X = c.", "f a 4."])
  p <- predOrFail prog ("f", 2)
  candidateClauses p [Just (IKAtom "a"), Nothing] === [0, 2, 3]
  candidateClauses p [Just (IKAtom "b"), Nothing] === [1, 2]
  candidateClauses p [Nothing, Just (IKInt 3)] === [2]
  candidateClauses p [Nothing, Nothing] === [0, 1, 2, 3]
  -- indexing never changes answers
  let src = unlines ["f a 1.", "f b 2.", "f X 3 <- X = c.", "f a 4."]
  run src "f a N?" === run ("f : noindex (any) (any).\n" ++ src) "f a N?"
  run src "f a N?" === ["N = 1", "N = 4"]

-- ---------------------------------------------------------------------------
-- CLP(Z)
-- ---------------------------------------------------------------------------

prop_clp_basic :: Property
prop_clp_basic = unit $ do
  assertAnswers "" "X #= 3 + 4?" ["X = 7"]
  assertAnswers "" "3 #= X + 1?" ["X = 2"]
  assertAnswers "" "X in 1..3, label [X]?" ["X = 1", "X = 2", "X = 3"]
  assertAnswers "" "X #> 3, X #< 6?" ["X in 4..5"]
  -- adjacent holes leave no empty interval between them
  assertAnswers "" "X in 10..30, X #!= 11, X #!= 12, X #!= 13?" ["X in 10 \\/ 14..30"]
  assertAnswers "" "X in 1..9, X #!= 3, X #!= 4, get_attr X clpz D?" ["D = union (1 .. 2) (5 .. 9), X in 1..2 \\/ 5..9"]
  -- a variable constraints mention but no domain narrows reads inf..sup
  assertAnswers "" "X #= Y + 1, get_attr X clpz D?" ["D = inf .. sup, X - Y #= 1"]
  -- `<` and `>` take a negative literal; `<-` stays whole
  assertAnswers "" "X = 0, X > -1, X >= -1, not (X < -1)?" ["X = 0"]
  assertAnswers "" "X in 0..5, Y in 0..5, X + Y #= 10?" ["X = 5, Y = 5"]
  assertAnswers "" "X in 1..10, X #!= 5, X #> 3, X #< 7, label [X]?" ["X = 4", "X = 6"]
  assertAnswers "" "X in 1..3, X #= 7?" ["false."]
  assertAnswers "" "X + Y #= 10?" ["X + Y #= 10"]
  assertErrorContains "" "label [X]?" "unbounded domain"
  assertErrorContains "" "X in 1..3, X = a?" "CLP(Z) expects an integer"

prop_clp_labeling_solves :: Property
prop_clp_labeling_solves = unit $ do
  assertAnswers "" "[X, Y] in 0..10, X + Y #= 10, X - Y #= 2, label [X, Y]?" ["X = 6, Y = 4"]
  assertAnswers "" "X in 1..2, Y in 1..2, all_different [X, Y], label [X, Y]?" ["X = 1, Y = 2", "X = 2, Y = 1"]
  assertAnswers "" "X in 1..3, Y #= X * 2, label [X]?" ["X = 1, Y = 2", "X = 2, Y = 4", "X = 3, Y = 6"]

prop_clp_queens :: Property
prop_clp_queens = unit $ do
  let prog =
        unlines
          [ "queens N Qs <- mklist N Qs, Qs in 1..N, safe Qs, label Qs.",
            "mklist 0 [].",
            "mklist N [_ | T] <- N > 0, N1 is N - 1, mklist N1 T.",
            "safe [].",
            "safe [Q | Qs] <- noattack Q Qs 1, safe Qs.",
            "noattack _ [] _.",
            "noattack Q [Q1 | Qs] D <- Q #!= Q1, Q #!= Q1 + D, Q #!= Q1 - D, D1 is D + 1, noattack Q Qs D1."
          ]
  assertAnswers prog "queens 4 Qs?" ["Qs = [2, 4, 1, 3]", "Qs = [3, 1, 4, 2]"]
  length (run prog "queens 6 Qs?") === 4

-- ---------------------------------------------------------------------------
-- Optimisation and breadboard acceptance
-- ---------------------------------------------------------------------------

prop_minimize :: Property
prop_minimize = unit $ do
  assertAnswers "" "minimize X (X = 3 ; X = 1 ; X = 2)?" ["X = 1"]
  assertAnswers "" "minimize X fail?" ["false."]
  assertAnswers "choice 1 first. choice 1 second." "minimize C (choice C P)?" ["C = 1, P = first"]
  assertAnswers "" "minimize X ((X = 2 ; X = 1), Y = X)?" ["X = 1, Y = 1"]
  assertAnswers "" "minimize X ((X = 2 ; X = 1), !), (Y = a ; Y = b)?" ["X = 2, Y = a", "X = 2, Y = b"]
  assertErrorContains "" "minimize X (X = 1 ; X is 1 / 0)?" "division by zero"
  assertErrorContains "" "minimize X true?" "not sufficiently instantiated"
  assertErrorContains "" "minimize X (X = 1.5)?" "expected an integer"
  -- A left-recursive generator is tabled; minimize sees its whole finite set.
  assertAnswers "gen 5. gen N <- gen M, N is M - 1, N >= 0." "minimize X (gen X)?" ["X = 0"]

prop_label_minimum :: Property
prop_label_minimum = unit $ do
  assertAnswers "" "X in 1..5, minimize (0 - X) (label [X])?" ["X = 5"]
  assertAnswers "" "X in 1..3, Y = X, minimize Y (label [X, Y])?" ["X = 1, Y = 1"]
  assertAnswers "" "[X, Y] in 1..4, X + Y #>= 5, minimize (X + Y) (label [X, Y])?" ["X = 1, Y = 4"]
  assertAnswers "" "X in 1..5, X #!= 1, X #!= 2, minimize X (label [X])?" ["X = 3"]
  assertAnswers "" "minimize 3 (label [])?" ["true."]
  assertErrorContains "" "minimize X (label [X])?" "unbounded domain"
  assertErrorContains "" "minimize X (label [])?" "not sufficiently instantiated"
  assertErrorContains "" "minimize 1.5 (label [])?" "expected an integer"
  assertErrorContains "" "minimize X (label [X | T])?" "proper list"
  assertErrorContains "" "minimize X (label [a])?" "integer variables"
  assertErrorContains "" "labeling [max X] [X]?" "use minimize Cost (label Vs)"
  -- A stale enumeration of the original domain would take effectively forever.
  quick <- evalIO $ timeout 10000000 $ CE.evaluate $
    run "" "X in 1..1000000000000, minimize X (label [X])?" == ["X = 1"]
  quick === Just True

prop_label_minimum_matches_exhaustive :: Property
prop_label_minimum_matches_exhaustive = property $ do
  a <- forAll (Gen.integral (Range.linear (-4) 4) :: Gen Integer)
  b <- forAll (Gen.integral (Range.linear (-4) 4) :: Gen Integer)
  lower <- forAll (Gen.integral (Range.linear (-3) 3) :: Gen Integer)
  required <- forAll (Gen.integral (Range.linear (-5) 8) :: Gen Integer)
  expression <- forAll $ Gen.element
    [show a ++ " * X + " ++ show b ++ " * Y", "X * Y", "abs (X - Y)"]
  let prefix = "[X, Y] in " ++ show lower ++ ".." ++ show (lower + 4)
        ++ ", X + Y #>= " ++ show required
        ++ ", X #!= " ++ show (lower + 2)
        ++ ", Cost #= " ++ expression ++ ", "
  prog <- loadOrFail ""
  exhaustive <- case parseQuery (prefix ++ "label [X, Y]?") of
    Left err -> annotate err >> failure
    Right q -> pure (solveAll prog q)
  summaryErrors exhaustive === []
  let cost answer = case lookup "Cost" (answerBindings answer) of
        Just (IntLit value) -> value
        other -> error ("missing cost: " ++ show other)
      expected = case summaryAnswers exhaustive of
        [] -> ["false."]
        answers -> [showAnswer (minimumBy (comparing cost) answers)]
  -- Tie order can change as the incumbent narrows domains. Compare minimum
  -- costs below; both optimisers must still return an exhaustive-search answer.
  let optimized = run "" (prefix ++ "minimize Cost (label [X, Y])?")
      aggregate = run "" (prefix ++ "minimize Cost (label [X, Y])?")
  aggregate === expected
  case summaryAnswers exhaustive of
    [] -> optimized === ["false."]
    answers -> do
      assert (all (`elem` map showAnswer answers) optimized)
      let optimal = [showAnswer ans | ans <- answers, cost ans == minimum (map cost answers)]
      case optimized of
        [answer] -> assert (answer `elem` optimal)
        _ -> failure

prop_breadboard_optimization :: Property
prop_breadboard_optimization = unit $ do
  source <- evalIO (readFile "examples/breadboard.infera")
  -- Preserve the previous exhaustive implementation as an independent oracle.
  let oracle = unlines
        [ "min_cost [cost C P] C P.",
          "min_cost [cost C P | T] BC BP <- min_cost T C1 P1, (C1 < C -> BC = C1, BP = P1 ; BC = C, BP = P).",
          "best_exhaustive Cs Ns Wired Placement Cost <- once (exhaustive Cs Ns Wired Sols), min_cost Sols Cost Placement.",
          "exhaustive Cs Ns Wired Sols <- multi_nets Cs Ns MNs, length MNs M, between 0 M K, choose K MNs Wired, windows Ws, member (win Lo Hi) Ws, findall (cost C P) (solve Cs Wired Lo Hi P, score P C) Sols, Sols != [].",
          "accept Circuit Result <- comps Circuit Cs, nets Cs Ns, best Cs Ns W P C, Result = result W P C.",
          "reference Circuit Result <- comps Circuit Cs, nets Cs Ns, best_exhaustive Cs Ns W P C, Result = result W P C."
        ]
  loaded <- evalIO (loadSource (source ++ "\n" ++ oracle))
  prog <- case loaded of
    Left err -> annotate err >> failure
    Right (p, _) -> pure p
  let solve text = case parseQuery text of
        Left err -> error err
        Right q -> solveAll prog q
  mapM_ (\circuit -> do
      annotate circuit
      let actual = solve ("accept " ++ circuit ++ " Result?")
          expected = solve ("reference " ++ circuit ++ " Result?")
      summaryErrors actual === []
      summaryErrors expected === []
      summaryExhausted actual === False
      summaryExhausted expected === False
      length (summaryAnswers actual) === 1
      map showAnswer (summaryAnswers actual) === map showAnswer (summaryAnswers expected)
      let reported = solve ("text (report " ++ circuit ++ ") S?")
      summaryErrors reported === []
      summaryExhausted reported === False
      length (summaryAnswers reported) === 1
      assert (any (isInfixOf "Breadboard" . showAnswer) (summaryAnswers reported))
    ) ["rc", "div", "tri"]

-- ---------------------------------------------------------------------------
-- Modules
-- ---------------------------------------------------------------------------

prop_modules_import_and_qualify :: Property
prop_modules_import_and_qualify = unit $ do
  tmp <- evalIO getTemporaryDirectory
  let modPath = tmp </> "mymod.infera"
      rootPath = tmp </> "infera_test_root.infera"
      modSrc = unlines ["<- noprelude.", "twice : det (int: <=) (int: =>).", "twice X Y <- Y is X * 2.", "helper 1."]
  evalIO (writeFile modPath modSrc)
  evalIO (writeFile rootPath (unlines ["<- noprelude.", "<- import \"./mymod\".", "main R <- mymod.twice 21 R.", "> main R?"]))
  res <- evalIO (loadFile rootPath)
  case res of
    Left err -> annotate err >> failure
    Right (prog, queries) -> do
      length queries === 1
      map predKey (programPreds prog) === [("mymod.twice", 2), ("mymod.helper", 1), ("main", 1)]
      case queries of
        (q : _) -> map showAnswer (summaryAnswers (solveAll prog q)) === ["R = 42"]
        [] -> failure
      -- declarations travel with the module
      tw <- predOrFail prog ("mymod.twice", 2)
      map sigDet (predDecls tw) === [Det]
  evalIO (writeFile rootPath "<- import \"./nope\".\n")
  bad <- evalIO (loadFile rootPath)
  case bad of
    Left err -> assert ("cannot find" `isInfixOf` err)
    Right _ -> failure

-- ---------------------------------------------------------------------------
-- Step 5: Fast attributes Stage 1/2 and std/bdd
-- ---------------------------------------------------------------------------

prop_attributes_stage1_and_stage2 :: Property
prop_attributes_stage1_and_stage2 = unit $ do
  let source = unlines
        [ "m.attr_unify_hook Expected Val <- Expected = Val.",
          "unused_attr X <- put_attr X m 1.",
          "pure_add X Y Z <- Z is X + Y."
        ]
  -- Stage 1: pure query in a file containing an unused attribute predicate runs cleanly.
  assertAnswers source "pure_add 20 22 Z?" ["Z = 42"]
  -- Stage 2: CLP(Z) singleton domain narrowing wakes attribute hook.
  assertAnswers source "put_attr X m Expected, X in 3..3?" ["X = 3, Expected = 3"]
  assertAnswers source "put_attr X m 4, X in 3..3?" ["false."]
  -- Stage 2: multiple attributed vars bound together wake in ascending (v, m) order.
  let multiSrc = unlines
        [ "a.attr_unify_hook Tag Val <- Tag = pair a Val.",
          "b.attr_unify_hook Tag Val <- Tag = pair b Val."
        ]
  assertAnswers multiSrc "put_attr X a T1, put_attr Y b T2, pair X Y = pair 10 20?"
    ["X = 10, T1 = pair a 10, Y = 20, T2 = pair b 20"]

data BExpr
  = BLit Bool
  | BVar Int
  | BNot BExpr
  | BAnd BExpr BExpr
  | BOr BExpr BExpr
  | BXor BExpr BExpr
  | BIff BExpr BExpr
  | BImp BExpr BExpr
  deriving (Show)

genBExpr :: Int -> Int -> Gen BExpr
genBExpr n 0 = Gen.choice [BLit <$> Gen.bool, BVar <$> Gen.int (Range.linear 0 (n - 1))]
genBExpr n depth = Gen.choice
  [ BLit <$> Gen.bool,
    BVar <$> Gen.int (Range.linear 0 (n - 1)),
    BNot <$> genBExpr n (depth - 1),
    BAnd <$> genBExpr n (depth - 1) <*> genBExpr n (depth - 1),
    BOr <$> genBExpr n (depth - 1) <*> genBExpr n (depth - 1),
    BXor <$> genBExpr n (depth - 1) <*> genBExpr n (depth - 1),
    BIff <$> genBExpr n (depth - 1) <*> genBExpr n (depth - 1),
    BImp <$> genBExpr n (depth - 1) <*> genBExpr n (depth - 1)
  ]

evalBExpr :: [Bool] -> BExpr -> Bool
evalBExpr env expr = case expr of
  BLit b -> b
  BVar i -> env !! i
  BNot a -> not (evalBExpr env a)
  BAnd a b -> evalBExpr env a && evalBExpr env b
  BOr a b -> evalBExpr env a || evalBExpr env b
  BXor a b -> evalBExpr env a /= evalBExpr env b
  BIff a b -> evalBExpr env a == evalBExpr env b
  BImp a b -> not (evalBExpr env a) || evalBExpr env b

renderBExpr :: BExpr -> String
renderBExpr expr = case expr of
  BLit True -> "true"
  BLit False -> "false"
  BVar i -> "(var " ++ show i ++ ")"
  BNot a -> "(not " ++ renderBExpr a ++ ")"
  BAnd a b -> "(and " ++ renderBExpr a ++ " " ++ renderBExpr b ++ ")"
  BOr a b -> "(or " ++ renderBExpr a ++ " " ++ renderBExpr b ++ ")"
  BXor a b -> "(xor " ++ renderBExpr a ++ " " ++ renderBExpr b ++ ")"
  BIff a b -> "(iff " ++ renderBExpr a ++ " " ++ renderBExpr b ++ ")"
  BImp a b -> "(implies " ++ renderBExpr a ++ " " ++ renderBExpr b ++ ")"

prop_bdd_truth_table_oracle :: Property
prop_bdd_truth_table_oracle = withTests 60 . property $ do
  n <- forAll (Gen.int (Range.linear 1 5))
  expr <- forAll (genBExpr n 3)
  tenths <- forAll (Gen.list (Range.singleton n) (Gen.int (Range.linear 1 9)))
  let weights = map (\k -> fromIntegral k / 10.0 :: Double) tenths
      allEnvs 0 = [[]]
      allEnvs k = [b : rest | b <- [False, True], rest <- allEnvs (k - 1)]
      satEnvs = [env | env <- allEnvs n, evalBExpr env expr]
      expectedCount = fromIntegral (length satEnvs) :: Integer
      envWeight env = product [if b then p else 1.0 - p | (b, p) <- zip env weights]
      expectedWeight = sum (map envWeight satEnvs)
      wList = "[" ++ concat (zipWith (++) ("" : repeat ", ") (map show weights)) ++ "]"
      qText = "bdd.bdd_new M0, bdd.bdd_formula " ++ renderBExpr expr ++ " M0 M B, "
        ++ "bdd.bdd_count " ++ show n ++ " B M Count, "
        ++ "bdd.bdd_weight " ++ wList ++ " B M Weight, "
        ++ "(once (bdd.bdd_model B M Model) -> Sat = yes ; Sat = no, Model = [])?"
  (prog, _) <- evalIO (loadSource "<- import \"std/bdd\".\n") >>= evalEither
  query <- evalEither (parseQuery qText)
  let summary = solveAll prog query
  summaryErrors summary === []
  case summaryAnswers summary of
    [ans] -> do
      lookup "Count" (answerBindings ans) === Just (IntLit expectedCount)
      case lookup "Weight" (answerBindings ans) of
        Just (FloatLit w) -> assert (abs (w - expectedWeight) < 1e-9)
        Just (IntLit w) -> assert (abs (fromIntegral w - expectedWeight) < 1e-9)
        other -> annotateShow other >> failure
      let expectedSat = if expectedCount > 0 then Atom "yes" else Atom "no"
      lookup "Sat" (answerBindings ans) === Just expectedSat
    other -> annotateShow other >> failure

prop_bdd_queens_and_probabilistic :: Property
prop_bdd_queens_and_probabilistic = unit $ do
  probSrc <- evalIO (readFile "examples/probabilistic.infera")
  (probProg, probQueries) <- evalIO (loadSource probSrc) >>= evalEither
  length probQueries === 2
  let queryFloat q = case summaryAnswers (solveAll probProg q) of
        [ans] -> case lookup "P" (answerBindings ans) of
          Just (FloatLit p) -> pure p
          other -> annotateShow other >> failure
        other -> annotateShow other >> failure
  case probQueries of
    [q1, q2] -> do
      p1 <- queryFloat q1
      p2 <- queryFloat q2
      assert (abs (p1 - 0.836) < 1e-9)
      assert (abs (p2 - 0.418) < 1e-9)
    _ -> failure
  -- 4-queens and 5-queens exact model counts via std/bdd card/all.
  let queensSrc = unlines
        [ "<- import \"std/bdd\".",
          "<- notable.",
          "between Lo Hi Lo <- Lo <= Hi.",
          "between Lo Hi X <- Lo < Hi, Lo1 is Lo + 1, between Lo1 Hi X.",
          "queens_count N Count <-",
          "  N1 is N - 1, NV is N * N,",
          "  findall (card [1] Vs) (between 0 N1 R, findall (var Id) (between 0 N1 C, Id is R * N + C) Vs) Rows,",
          "  findall (card [1] Vs) (between 0 N1 C, findall (var Id) (between 0 N1 R, Id is R * N + C) Vs) Cols,",
          "  DMax is 2 * N1, DMin is 0 - N1,",
          "  findall (card [0, 1] Vs) (between 0 DMax S, findall (var Id) (between 0 N1 R, C is S - R, C >= 0, C <= N1, Id is R * N + C) Vs, Vs = [_, _ | _]) D1,",
          "  findall (card [0, 1] Vs) (between DMin N1 D, findall (var Id) (between 0 N1 R, C is R - D, C >= 0, C <= N1, Id is R * N + C) Vs, Vs = [_, _ | _]) D2,",
          "  bdd.bdd_new M0,",
          "  bdd.bdd_formula (all Rows) M0 M1 B1,",
          "  bdd.bdd_formula (all Cols) M1 M2 B2,",
          "  bdd.bdd_formula (all D1) M2 M3 B3,",
          "  bdd.bdd_formula (all D2) M3 M4 B4,",
          "  bdd.bdd_ite B1 B2 0 M4 M5 B12,",
          "  bdd.bdd_ite B12 B3 0 M5 M6 B123,",
          "  bdd.bdd_ite B123 B4 0 M6 M7 BAll,",
          "  bdd.bdd_count NV BAll M7 Count."
        ]
  (qProg, _) <- evalIO (loadSource queensSrc) >>= evalEither
  let countFor n = do
        q <- evalEither (parseQuery ("queens_count " ++ show n ++ " C?"))
        pure (map showAnswer (summaryAnswers (solveAll qProg q)))
  countFor 4 >>= (=== ["C = 2"])
  countFor 5 >>= (=== ["C = 10"])

-- ---------------------------------------------------------------------------
-- Step 7: std/clpb, std/clpq, and std/delimited
-- ---------------------------------------------------------------------------

prop_constraint_regressions :: Property
prop_constraint_regressions = unit $ do
  let src = unlines
        [ "<- import \"std/clpq\".",
          "<- import \"std/clpb\".",
          "face : unsafe.", "excluded : unsafe.",
          "face M <- clpq.lin (X >= 0), clpq.lin (Y >= 0), clpq.lin (X + Y >= 1), clpq.lin (X != 0), clpq.lin_min (X + Y) M, X = 1, Y = 0.",
          "excluded M <- clpq.lin (X + Y >= 1), clpq.lin (X + Y != 1), clpq.lin_min (X + Y) M."
        ]
  (prog, _) <- evalIO (loadSource src) >>= evalEither
  let solve text = do
        annotate text
        q <- evalEither (parseQuery text)
        let summary = solveAll prog q
        summaryErrors summary === []
        summaryExhausted summary === False
        pure (summaryAnswers summary)
      answers text = map showAnswer <$> solve text
  -- Removing one point from the optimal face can leave a valid optimum.
  answers "face M?" >>= (=== ["M = 1"])
  answers "excluded M?" >>= (=== [])
  answers "clpq.lin (X >= 0), clpq.lin (X != 0), clpq.lin_min X M?" >>= (=== [])
  answers "clpq.lin (X <= 5), clpq.lin (X != 5), clpq.lin_max X M?" >>= (=== [])
  answers "clpq.lin (X > 0), clpq.lin_min X M?" >>= (=== [])
  answers "clpq.lin (X <= 5), clpq.lin (X != 4), clpq.lin_max X M, X = 3?" >>= (=== ["X = 3, M = 5"])
  let ratio n d expected = do
        rows <- solve ("clpq.rat_float (rat " ++ show (n :: Integer) ++ " " ++ show (d :: Integer) ++ ") F?")
        map (lookup "F" . answerBindings) rows === [Just (FloatLit expected)]
  ratio 1000000000000999999 1000000000000000001 1.000000000001
  ratio (10^(400::Int)) (3 * 10^(400::Int)) (1/3)
  ratio (-1) 2 (-0.5)
  answers "clpq.rat_float (rat 1 0) F?" >>= (=== [])
  answers "clpb.sat (or X (not X))?" >>= (=== ["clpb.sat (or X (not X))"])
  answers "clpb.sat (or (or X (not X)) Y)?" >>=
    (=== ["clpb.sat (and (or X (not X)) (or Y (not Y)))"])
  answers "clpb.sat (or (and X 0) (or Y Z))?" >>=
    (=== ["clpb.sat (and (or Y Z) (or X (not X)))"])
  answers "clpb.sat (or (or X (not X)) Y), Y = 2?" >>= (=== [])

prop_step7_clpb_clpq_delimited :: Property
prop_step7_clpb_clpq_delimited = unit $ do
  let answersOf prog qtext = do
        q <- evalEither (parseQuery qtext)
        pure (map showAnswer (summaryAnswers (solveAll prog q)))
  -- CLP(B) circuit equivalence example
  (circProg, _) <- evalIO (loadFile "examples/circuit_equiv.infera") >>= evalEither
  answersOf circProg "adders_equivalent T?" >>= (=== ["T = 1"])
  qFault <- evalEither (parseQuery "faulty_counterexample As Bs Cin ROut FOut?")
  assert (not (null (summaryAnswers (solveAll circProg qFault))))
  -- CLP(Q) exact rationals, simplex, optimization, and float refusal
  let clpqSrc = unlines
        [ "<- import \"std/clpq\".",
          "test_lin : unsafe.",
          "test_lin X Y <- clpq.lin (X + Y = 10), clpq.lin (X - Y = 4).",
          "test_min : unsafe.",
          "test_min X Y M <- clpq.lin (X >= 0), clpq.lin (Y >= 0), clpq.lin (X + Y >= 5), clpq.lin_min (2 * X + 3 * Y) M, clpq.lin (2 * X + 3 * Y = M).",
          "test_float : unsafe.",
          "test_float X <- clpq.lin (X = 1.5)."
        ]
  (clpqProg, _) <- evalIO (loadSource clpqSrc) >>= evalEither
  answersOf clpqProg "test_lin X Y?" >>= (=== ["X = 7, Y = 3"])
  answersOf clpqProg "test_min X Y M?" >>= (=== ["X = 5, Y = 0, M = 10"])
  qFloat <- evalEither (parseQuery "test_float X?")
  assert (not (null (summaryErrors (solveAll clpqProg qFloat))))
  -- Delimited continuations (std/delimited)
  let delimSrc = unlines
        [ "<- import \"std/delimited\".",
          "comp Out <- delimited.shift (choose X), Out is X * 10.",
          "run_demo Out <- delimited.reset (comp Out) (choose X) K, (X = 1 ; X = 2), delimited.resume K."
        ]
  (delimProg, _) <- evalIO (loadSource delimSrc) >>= evalEither
  answersOf delimProg "run_demo Out?" >>= (=== ["Out = 10", "Out = 20"])

-- ---------------------------------------------------------------------------

inferaGroup :: Group
inferaGroup =
  Group
    "Infera v2"
    [ ("parse atom", prop_parse_atom),
      ("parse int", prop_parse_int),
      ("parse vars numbered", prop_parse_var_is_numbered),
      ("parse lists as cons", prop_parse_list_is_cons),
      ("parse arithmetic", prop_parse_arith),
      ("parse operators", prop_parse_operators),
      ("parse declarations", prop_parse_declaration),
      ("parse hash comments", prop_parse_hash_comment),
      ("parse nocrash", prop_parse_nocrash),
      ("show terms", prop_show_roundtrip),
      ("unify atoms", prop_unify_atoms),
      ("unify var binds", prop_unify_var_binds),
      ("unify occurs check", prop_unify_occurs_check),
      ("unify compound", prop_unify_compound),
      ("unify prefers older var", prop_unify_prefers_older_variable),
      ("engine lists", prop_engine_lists),
      ("engine arithmetic", prop_engine_arith_in_heads),
      ("engine arithmetic as data", prop_engine_arith_as_data),
      ("term toolkit generated", prop_term_toolkit_generated),
      ("term toolkit edges", prop_term_toolkit_edges),
      ("attributed variable boundaries", prop_attributes_boundaries),
      ("attributes stage 1 and stage 2", prop_attributes_stage1_and_stage2),
      ("bdd truth table oracle", prop_bdd_truth_table_oracle),
      ("bdd queens and probabilistic", prop_bdd_queens_and_probabilistic),
      ("constraint extrema, rounding and residuals", prop_constraint_regressions),
      ("step 7 clpb clpq delimited", prop_step7_clpb_clpq_delimited),
      ("engine cut", prop_engine_cut),
      ("engine control", prop_engine_control),
      ("engine disequality", prop_engine_disequality),
      ("engine dcg", prop_engine_dcg),
      ("engine output", prop_engine_output),
      ("engine strings", prop_engine_strings),
      ("engine depth limit", prop_engine_depth_limit),
      ("decl modes and sorts", prop_decl_modes_and_sorts),
      ("decl determinism", prop_decl_determinism),
      ("decl multiple modes", prop_decl_multiple_modes),
      ("infer signatures", prop_infer_signatures),
      ("infer guards", prop_infer_guards),
      ("infer commit is sound", prop_infer_commit_is_sound),
      ("infer stdlib golden", prop_infer_stdlib_golden),
      ("infer alias guard is sound", prop_infer_alias_guard_is_sound),
      ("effects require unsafe", prop_effects_require_unsafe),
      ("dcg output", prop_dcg_output),
      ("dynamic facts", prop_dynamic_facts),
      ("read file", prop_read_file),
      ("infer tabling defaults", prop_infer_tabling_defaults),
      ("tabling left recursion", prop_tabling_left_recursion),
      ("tabling memoises", prop_tabling_memoises),
      ("notable generator streams", prop_notable_generator_streams),
      ("indexing candidates", prop_indexing_candidates),
      ("clp basic", prop_clp_basic),
      ("clp labeling", prop_clp_labeling_solves),
      ("clp queens", prop_clp_queens),
      ("minimum search", prop_minimize),
      ("branch-and-bound labeling", prop_label_minimum),
      ("minimum matches exhaustive", prop_label_minimum_matches_exhaustive),
      ("breadboard optimization", prop_breadboard_optimization),
      ("modules", prop_modules_import_and_qualify)
    ]
