{-# LANGUAGE TemplateHaskell #-}
-- | Shipped, embedded standard modules, and the linker that turns a root file
-- and everything it imports into one list of items with resolved names.
--
-- Every file is a namespace. @<- import "std/dcg".@ and
-- @<- import "./lib/shapes".@ make @dcg.number@ and @shapes.area@ callable;
-- @number <- alias dcg.number.@ lets the importing file write @number@. A bare
-- name in a file means, in order: that file's own predicate, one of its
-- aliases, a prelude predicate (std/list, std/order, std/aggregate, unless
-- the file says @<- noprelude.@), or a builtin. The rule applies wherever the
-- name is written, also as data (@maplist double Xs@), so a library always
-- reaches its own definitions and a program's definitions replace a library
-- name only in that program.
module Infera.Standard
  ( standardModule,
    UnitSource (..),
    ImportResolver,
    noFileImports,
    linkProgram,
    reservedNames,
    preludeModules,
  )
where

import Control.Monad (foldM, forM, forM_, when)
import Data.Char (isAlphaNum, isLower)
import Data.List (isPrefixOf, nub)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Infera.Error (removedName)
import Infera.Syntax
import Language.Haskell.TH.Syntax (addDependentFile, lift, runIO)

sources :: [(String, String)]
sources =
  $( do
       let names = ["list", "order", "aggregate", "assoc", "str", "dcg", "coroutine", "io", "net", "os", "verify", "bdd", "clpz", "clpb", "clpq", "delimited"]
       pairs <-
         mapM
           ( \n -> do
               let path = "std/" ++ n ++ ".infera"
               addDependentFile path
               src <- runIO (readFile path)
               pure ("std/" ++ n, src)
           )
           names
       lift pairs
   )

standardModule :: String -> Either String [LocatedTopLevel]
standardModule name = maybe (Left ("Unknown standard module: " ++ name)) id (lookup name parsedModules)

parsedModules :: [(String, Either String [LocatedTopLevel])]
parsedModules = [(name, parse name src) | (name, src) <- sources]
  where
    parse name src = either (Left . snd) Right (parseLocatedFile ("<" ++ name ++ ">") src)

-- | The modules every file sees without importing them.
preludeModules :: [String]
preludeModules = ["std/list", "std/order", "std/aggregate"]

-- | Names the parser produces for operators and lists. A file cannot define
-- them, and the linker never rewrites them.
reservedNames :: Set.Set String
reservedNames = Set.fromList (["nil", "cons", "access", "not", "call", "!", "true", "fail"] ++ operatorNames)
  where
    operatorNames = ["^", "mul", "div", "mod", "plus", "minus", "range", "gte", "lte", "gt", "lt", "fd_ge", "fd_le", "fd_gt", "fd_lt", "int_eq", "fd_ne", "equiv", "neq", "unify", "is", "in", ",", "->", ";"]

-- | Where a unit comes from: the root file, a standard module or an imported
-- file (by canonical path).
data UnitSource = RootSource | StdSource String | FileSource FilePath
  deriving (Eq, Ord, Show)

-- | Resolve a relative import written in a file: given the importing file's
-- path and the reference, the canonical path and parsed items of the target.
-- An error may carry its own location (a parse error in the imported file);
-- otherwise it is reported at the import.
type ImportResolver m = FilePath -> String -> m (Either (Maybe SourceSpan, String) (FilePath, [LocatedTopLevel]))

-- | For source that is not a file (program text in tests and the prompt).
noFileImports :: Monad m => ImportResolver m
noFileImports _ ref = pure (Left (Nothing, "cannot import " ++ show ref ++ ": only a file can import other files"))

data Unit = Unit
  { unitSource :: UnitSource,
    unitFile :: FilePath,
    unitPrefix :: String,
    unitItems :: [LocatedTopLevel],
    unitImports :: Map String UnitSource,
    unitAliases :: [(String, String, SourceSpan)],
    unitPrelude :: Bool
  }

type LinkError = (SourceSpan, String)

-- | Load and link a root file. The root's own names stay as written; every
-- other unit's names get its namespace as prefix (@dcg.number@). Prelude
-- predicates keep their bare names unless the root defines the same name.
linkProgram :: Monad m => ImportResolver m -> FilePath -> [LocatedTopLevel] -> m (Either LinkError [LocatedTopLevel])
linkProgram resolver rootFile rootItems = do
  gathered <- gather resolver rootFile rootItems
  pure (gathered >>= link)

-- ─── GATHERING ───────────────────────────────────────────────────────────────

directiveImport :: TopLevel -> Maybe (String, Maybe String)
directiveImport item = case item of
  TLDirective [Compound "import" [StrLit ref]] -> Just (ref, Nothing)
  TLDirective [Compound "import" [StrLit ref, Atom "as", Atom q]] -> Just (ref, Just q)
  _ -> Nothing

isNoPrelude :: TopLevel -> Bool
isNoPrelude item = item == TLDirective [Atom "noprelude"]

aliasOf :: TopLevel -> Maybe (String, String)
aliasOf item = case item of
  TLClause (Clause (Atom name) [Compound "alias" [Atom target]] _) -> Just (name, target)
  _ -> Nothing

isIdentifier :: String -> Bool
isIdentifier (c : cs) = isLower c && all (\x -> isAlphaNum x || x == '_') cs
isIdentifier [] = False

lastPart :: String -> String
lastPart = reverse . takeWhile (/= '/') . reverse

wholeFile :: FilePath -> SourceSpan
wholeFile file = SourceSpan file 1 1 1 2

gather :: Monad m => ImportResolver m -> FilePath -> [LocatedTopLevel] -> m (Either LinkError [Unit])
gather resolver rootFile rootItems = go [(RootSource, rootFile, rootItems, "")] Map.empty []
  where
    -- Pending units, the units done so far (by source) and their order.
    go [] done order = pure (Right [done Map.! s | s <- reverse order])
    go ((source, file, items, prefix) : rest) done order
      | Map.member source done = go rest done order
      | otherwise = do
          let prelude = not (any (isNoPrelude . locatedItem) items)
              taken = Set.fromList (map unitPrefix (Map.elems done) ++ [p | (_, _, _, p) <- rest])
          imports <- forM [(i, imp) | i <- items, Just imp <- [directiveImport (locatedItem i)]] $ \(i, (ref, as)) ->
            resolveImport file (locatedSpan i) ref as
          case mapM_ badDirective items >> sequence imports of
            Left err -> pure (Left err)
            Right resolved -> do
              let explicit = [(q, src, sp) | (q, src, sp, _) <- resolved]
                  implicit = [(lastPart m, StdSource m, wholeFile file) | prelude, m <- preludeModules, lastPart m `notElem` [q | (q, _, _) <- explicit]]
                  clashes = [(sp, q) | (q, src, sp) <- explicit, (q', src', _) <- explicit, q == q', src /= src']
              case clashes of
                (sp, q) : _ ->
                  pure (Left (sp, "two imports are named " ++ q ++ "; give one another name with: <- import \"...\" as NAME."))
                [] -> do
                  let aliases = [(name, target, locatedSpan i) | i <- items, Just (name, target) <- [aliasOf (locatedItem i)]]
                      kept = [i | i <- items, keep (locatedItem i)]
                      unit = Unit source file prefix kept (Map.fromList [(q, src) | (q, src, _) <- explicit ++ implicit]) aliases prelude
                      fresh = [(src, f, its, choosePrefix taken src q) | (q, src, _, Just (f, its)) <- resolved]
                      prel = [(StdSource m, "<" ++ m ++ ">", its, lastPart m) | prelude, m <- preludeModules, Right its <- [standardModule m]]
                  go (rest ++ fresh ++ prel) (Map.insert source unit done) (source : order)
    keep item = case item of
      TLDirective _ | Just _ <- directiveImport item -> False
      _ | isNoPrelude item -> False
      _ | Just _ <- aliasOf item -> False
      _ -> True
    badDirective i = case locatedItem i of
      item@(TLDirective goals)
        | Just _ <- directiveImport item -> Right ()
        | isNoPrelude item -> Right ()
        | goals `elem` map (\d -> [Atom d]) ["table", "notable", "index", "noindex"] -> Right ()
        | Compound "import" _ : _ <- goals ->
            Left (locatedSpan i, "an import is written <- import \"PATH\". or <- import \"PATH\" as NAME., with NAME starting with a lower-case letter")
        | otherwise -> Left (locatedSpan i, "unknown directive: " ++ unwords (map show goals))
      _ -> Right ()
    choosePrefix taken source q = case source of
      StdSource m -> lastPart m
      _ -> head [p | p <- q : [q ++ "~" ++ show n | n <- [2 :: Int ..]], Set.notMember p taken, p `notElem` map lastPart stdNames]
    stdNames = map fst sources
    resolveImport file sp ref as = do
      let qualifier = maybe (defaultQualifier ref) id as
          named src loaded
            | not (isIdentifier qualifier) =
                Left (sp, "the import " ++ show ref ++ " needs a name that starts with a lower-case letter: <- import " ++ show ref ++ " as NAME.")
            | otherwise = Right (qualifier, src, sp, loaded)
      if "std/" `isPrefixOf` ref
        then pure $ case standardModule ref of
          Left err -> Left (sp, err)
          Right items -> named (StdSource ref) (Just ("<" ++ ref ++ ">", items))
        else
          if "./" `isPrefixOf` ref || "../" `isPrefixOf` ref
            then do
              loaded <- resolver file ref
              pure $ case loaded of
                Left (at, err) -> Left (maybe sp id at, err)
                Right (path, items) -> named (FileSource path) (Just (path, items))
            else
              pure . Left . (,) sp $
                if '#' `elem` ref
                  then "module IDs are gone: import the file by its path, relative to this file, without the extension, as <- import \"./" ++ takeWhile (/= '#') ref ++ "\"."
                  else "an import names a standard module (\"std/dcg\") or a file relative to this one (\"./" ++ ref ++ "\")"
    defaultQualifier ref = lastPart ref

-- ─── LINKING ─────────────────────────────────────────────────────────────────

-- | Names a unit defines: clause heads and declarations without a qualifier.
ownNames :: Unit -> Set.Set String
ownNames unit = Set.fromList (filter ('.' `notElem`) (definedNames unit))

definedNames :: Unit -> [String]
definedNames unit =
  nub
    ( [f | i <- unitItems unit, TLClause c <- [locatedItem i], Just (f, _) <- [clauseKey c]]
        ++ [declName d | i <- unitItems unit, TLDecl d <- [locatedItem i]]
    )

link :: [Unit] -> Either LinkError [LocatedTopLevel]
link units = do
  forM_ units checkReserved
  let bySource = Map.fromList [(unitSource u, u) | u <- units]
      owns = Map.fromList [(unitSource u, ownNames u) | u <- units]
      rootOwn = Map.findWithDefault Set.empty RootSource owns
      isPreludeUnit src = case src of StdSource m -> m `elem` preludeModules; _ -> False
      internal src name = case src of
        RootSource -> name
        _
          | isPreludeUnit src, Set.notMember name rootOwn -> name
          | otherwise -> unitPrefix (bySource Map.! src) ++ "." ++ name
      -- Prelude names by the module that defines them, first module first.
      preludeNames = Map.fromListWith (\_ old -> old) [(n, src) | m <- reverse preludeModules, let src = StdSource m, Map.member src owns, n <- Set.toList (owns Map.! src)]
      -- Qualified heads whose namespace a file does not import name
      -- themselves, such as attribute hooks (boolean.attr_unify_hook).
      literal unit = Set.fromList [n | n <- definedNames unit, Just (q, _) <- [splitQualified n], Map.notMember q (unitImports unit)]
      literals = Set.insert "clpz.attribute_goals" (Set.unions (map literal units))
      resolveQualified unit name = case splitQualified name of
        Just (q, f)
          | Just src <- Map.lookup q (unitImports unit) ->
              if Set.member f (Map.findWithDefault Set.empty src owns)
                then Right (internal src f)
                else Left (q ++ " has no predicate " ++ f ++ removedHint f)
          | Set.member name literals -> Right name
          | otherwise -> Left ("unknown namespace " ++ q ++ " in " ++ name ++ "; import it first, as <- import \"std/" ++ q ++ "\". or <- import \"./" ++ q ++ "\".")
        Nothing -> Right name
      removedHint f = case [use | arity <- [0 .. 4], Just use <- [removedName (f, arity)]] of
        use : _ -> "; " ++ f ++ " was removed in Infera 3.0: use " ++ use
        [] -> ""
  resolved <- forM units $ \unit -> do
    let own = owns Map.! unitSource unit
    aliases <- foldM (addAlias unit own resolveQualified) Map.empty (unitAliases unit)
    let resolveName name
          | Set.member name reservedNames = Right name
          | (q, ':' : f) <- break (== ':') name, isIdentifier q, isIdentifier f =
              Left ("a qualified name is written " ++ q ++ "." ++ f ++ ", not " ++ name)
          | Just _ <- splitQualified name = resolveQualified unit name
          | Set.member name own = Right (internal (unitSource unit) name)
          | Just target <- Map.lookup name aliases = Right target
          | unitPrelude unit, Just src <- Map.lookup name preludeNames = Right (internal src name)
          | otherwise = Right name
    items <- mapM (resolveItem resolveName) [i | i <- unitItems unit, keepFrom (unitSource unit) (locatedItem i)]
    pure (unitSource unit, items)
  -- Libraries first, then imported files in the order they were found, then
  -- the root.
  let order src = case src of StdSource _ -> 0 :: Int; FileSource _ -> 1; RootSource -> 2
      ranked = [items | o <- [0, 1, 2], (src, items) <- resolved, order src == o]
  pure (concat ranked)
  where
    -- Queries of an imported file do not run.
    keepFrom src item = case (src, item) of
      (RootSource, _) -> True
      (_, TLQuery _) -> False
      _ -> True

addAlias :: Unit -> Set.Set String -> (Unit -> String -> Either String String) -> Map String String -> (String, String, SourceSpan) -> Either LinkError (Map String String)
addAlias unit own resolveQualified acc (name, target, sp) = do
  when (Set.member name own) $
    Left (sp, "alias " ++ name ++ " clashes with this file's own predicate " ++ name)
  when (Map.member name acc) $
    Left (sp, "alias " ++ name ++ " is given twice")
  case splitQualified target of
    Nothing -> Left (sp, "an alias names a qualified predicate, as in " ++ name ++ " <- alias dcg." ++ name ++ ".")
    Just _ -> case resolveQualified unit target of
      Left err -> Left (sp, err)
      Right resolved -> Right (Map.insert name resolved acc)

splitQualified :: String -> Maybe (String, String)
splitQualified name = case break (== '.') name of
  (q, '.' : f) | not (null q), not (null f) -> Just (q, f)
  _ -> Nothing

-- | A file may not define a name the parser uses for operators and lists.
checkReserved :: Unit -> Either LinkError ()
checkReserved unit = case unitSource unit of
  -- The root's names are never rewritten, so only an imported file's
  -- definition of such a name would collide with the operators in it.
  FileSource _ ->
    forM_ (unitItems unit) $ \i -> case locatedItem i of
      TLClause c
        | Just (name, arity) <- clauseKey c,
          Set.member name reservedNames ->
            Left (maybe (locatedSpan i) id (locatedHeadSpan i), name ++ "/" ++ show arity ++ " is a name the language uses for an operator or for lists; rename the predicate")
      _ -> Right ()
  _ -> Right ()

resolveItem :: (String -> Either String String) -> LocatedTopLevel -> Either LinkError LocatedTopLevel
resolveItem resolveName item = do
  let failAt err = Left (maybe (locatedSpan item) id (locatedHeadSpan item), err)
      term t = either (const t) id (resolveTerm t)
      resolveTerm t = case t of
        Atom s -> Atom <$> resolveName s
        Compound f as -> Compound <$> resolveName f <*> mapM resolveTerm as
        _ -> Right t
      check ts = mapM_ resolveTerm ts
      unitTerms = case locatedItem item of
        TLClause (Clause h b _) -> h : b
        TLQuery q -> queryGoals q
        TLDirective ts -> ts
        TLDecl d -> [Atom (declName d)]
  either failAt Right (check unitTerms)
  let rewritten = case locatedItem item of
        TLClause (Clause h b n) -> TLClause (Clause (term h) (map term b) n)
        TLQuery q -> TLQuery q {queryGoals = map term (queryGoals q)}
        TLDirective ts -> TLDirective (map term ts)
        TLDecl d -> TLDecl d {declName = either (const (declName d)) id (resolveName (declName d))}
  pure
    item
      { locatedItem = rewritten,
        locatedGoalSpans = [(term t, sp) | (t, sp) <- locatedGoalSpans item]
      }

