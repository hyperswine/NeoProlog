-- | Loading files: imports by path, editor buffer overrides, and the checks
-- that run before a program is built. Name resolution is in
-- "Infera.Standard" ('linkProgram').
module Infera.Module
  ( loadSource,
    loadFile,
    loadRunnable,
    loadLocatedFile,
    loadLocatedWithSources,
    linkText,
    builtinClash,
    buildChecked,
    preloadFiles,
    fileGoals,
    hasOldExtension,
    oldExtensionMessage,
  )
where

import qualified Control.Exception as CE
import Control.Monad (forM_)
import Data.Functor.Identity (runIdentity)
import Data.List (nub)
import qualified Data.IntMap.Strict as IM
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import Infera.Effects (effectKeys, effectViolations)
import Infera.Standard (linkProgram, noFileImports)
import Infera.Infer (builtinDet, inferProgram)
import Infera.Trace (sourceMap)
import Infera.Purity (describeViolation, programViolations)
import Infera.Program
import Infera.Syntax
import System.Directory (canonicalizePath, doesFileExist, getCurrentDirectory)
import System.FilePath (takeDirectory, takeExtension, (<.>), (</>))

-- | Whether a source file still has the 2.x extension. 3.x reads both, so
-- this only decides whether to warn; 4.0 stops reading it.
hasOldExtension :: FilePath -> Bool
hasOldExtension path = takeExtension path == ".nprolog"

oldExtensionMessage :: String
oldExtensionMessage = "the .nprolog extension is deprecated and 4.0 will not read it; rename the file to .infera"

-- | Build and analyse a program, refusing it when a predicate performs
-- effects without an @unsafe@ declaration.
buildChecked :: [TopLevel] -> Either String Program
buildChecked items =
  let prog = inferProgram (buildProgram items)
   in case effectViolations prog of
        (key,msg):_ -> Left ("io-error: " ++ show key ++ ": " ++ msg)
        [] -> case programViolations prog of
          [] -> Right prog
          ((key, g) : _) -> Left ("unsafe-call: " ++ describeViolation prog key g)

-- | Literal file paths named by read_file / phrase_from_file goals.
fileGoals :: [Term] -> [String]
fileGoals = nub . concatMap go
  where
    go t = case t of
      Compound "read_file" [StrLit p, _] -> [p]
      Compound "phrase_from_file" [_, StrLit p] -> [p]
      Compound _ as -> concatMap go as
      _ -> []

-- | Read the files a program and its queries refer to, so the pure engine can
-- serve them.  Missing files are reported when the goal runs, not here.
preloadFiles :: Program -> [Term] -> IO Program
preloadFiles prog goals = do
  let wanted = [p | p <- fileGoals goals, not (Map.member p (progFiles prog))]
  loaded <- mapM readOne wanted
  return (addFiles [(p, c) | (p, Just c) <- zip wanted loaded] prog)
  where
    readOne p = do
      r <- CE.try (readFile p >>= \c -> length c `seq` return c) :: IO (Either CE.IOException String)
      return (either (const Nothing) Just r)

programGoals :: Program -> [Term]
programGoals prog = concat [clauseBody cl | p <- programPreds prog, cl <- IM.elems (predClauses p)]

-- | Load program source text. Relative imports resolve from the current
-- folder, as if the text were a file there.
loadSource :: String -> IO (Either String (Program, [Query]))
loadSource src = do
  here <- getCurrentDirectory
  let root = here </> "<source>"
  case parseLocatedFile root src of
    Left (_, err) -> pure (Left err)
    Right items -> do
      linked <- CE.try (linkProgram (resolveFile Map.empty) root items)
      case linked of
        Left err -> pure (Left (show (err :: CE.IOException)))
        Right (Left (_, err)) -> pure (Left err)
        Right (Right located) -> case checkBuiltins located >> buildChecked (map locatedItem located) of
          Left err -> pure (Left err)
          Right prog -> do
            let queries = [query | item <- located, TLQuery query <- [locatedItem item]]
                sourced = prog {progSources = sourceMap located}
            loaded <- preloadFiles sourced (programGoals sourced ++ concatMap queryGoals queries)
            pure (Right (loaded, queries))

-- | Link program text that imports no files (standard modules only).
linkText :: FilePath -> [LocatedTopLevel] -> Either String [LocatedTopLevel]
linkText name items = either (Left . snd) Right (runIdentity (linkProgram noFileImports name items))

-- Run mode loads code and source maps without reading any legacy literal
-- paths or inline-query inputs ahead of execution.
loadRunnable :: FilePath -> IO (Either String Program)
loadRunnable path = do
  loaded <- loadLocatedFile path
  pure $ do
    items <- either (Left . snd) Right loaded
    checkBuiltins items
    p <- buildChecked (map locatedItem items)
    pure p {progSources = sourceMap items}

loadFile :: FilePath -> IO (Either String (Program, [Query]))
loadFile path = do
  result <- loadLocatedFile path
  case result of
    Left (_, err) -> pure (Left err)
    Right located -> case checkBuiltins located >> buildChecked (map locatedItem located) of
      Left err -> pure (Left err)
      Right program -> do
        let queries = [query | item <- located, TLQuery query <- [locatedItem item]]
            sourced = program {progSources = sourceMap located}
        loaded <- preloadFiles sourced (programGoals sourced ++ concatMap queryGoals queries)
        pure (Right (loaded, queries))

-- | Load a file and everything it imports, keeping each item's file and range.
-- Queries of imported files are dropped.
loadLocatedFile :: FilePath -> IO (Either (SourceSpan, String) [LocatedTopLevel])
loadLocatedFile = loadLocatedWithSources []

-- | Source overrides use the original file's identity and import context.
-- This lets editors check unsaved roots and dependencies without replacing
-- their files on disk. Paths are canonicalised before lookup.
loadLocatedWithSources :: [(FilePath, String)] -> FilePath -> IO (Either (SourceSpan, String) [LocatedTopLevel])
loadLocatedWithSources sources path = do
  result <- CE.try $ do
    overrides <- Map.fromList <$> mapM (\(file, src) -> do
      absolute <- canonicalizePath file
      pure (absolute, src)) sources
    absolute <- canonicalizePath path
    root <- readSource overrides absolute
    case root of
      Left err -> pure (Left (SourceSpan path 1 1 1 2, err))
      Right src -> case parseLocatedFile absolute src of
        Left err -> pure (Left err)
        Right items -> do
          linkProgram (resolveFile overrides) absolute items
  pure $ case result of
    Left ex -> Left (SourceSpan path 1 1 1 2, show (ex :: CE.IOException))
    Right value -> value

readSource :: Map.Map FilePath String -> FilePath -> IO (Either String String)
readSource overrides file = case Map.lookup file overrides of
  Just src -> pure (Right src)
  Nothing -> do
    r <- CE.try (readFile file >>= \s -> length s `seq` pure s)
    pure (either (\ex -> Left (show (ex :: CE.IOException))) Right r)

-- | Find an imported file: the reference is relative to the importing file and
-- has no extension. @.infera@ is tried first, then the 2.x @.nprolog@.
resolveFile :: Map.Map FilePath String -> FilePath -> String -> IO (Either (Maybe SourceSpan, String) (FilePath, [LocatedTopLevel]))
resolveFile overrides importer ref = do
  let base = takeDirectory importer </> ref
      candidates = [base <.> "infera", base <.> "nprolog"]
  found <- firstExisting candidates
  case found of
    Nothing -> pure (Left (Nothing, "cannot find " ++ ref ++ ": looked for " ++ base <.> "infera"))
    Just file -> do
      absolute <- canonicalizePath file
      src <- readSource overrides absolute
      pure $ case src of
        Left err -> Left (Just (SourceSpan absolute 1 1 1 2), err)
        Right text -> case parseLocatedFile absolute text of
          Left (at, err) -> Left (Just at, err)
          Right items -> Right (absolute, items)
  where
    firstExisting [] = pure Nothing
    firstExisting (p : ps) = do
      inOverride <- (\a -> Map.member a overrides) <$> canonicalizePath p
      e <- doesFileExist p
      if e || inOverride then pure (Just p) else firstExisting ps

-- | Defining a builtin is an error: calls always go to the builtin, so the
-- clauses would never run.
builtinClash :: [LocatedTopLevel] -> Either (SourceSpan, String) ()
builtinClash located =
  forM_ located $ \item -> case locatedItem item of
    TLClause c
      | Just key@(name, arity) <- clauseKey c,
        isBuiltinKey key,
        not (isLibrary (spanFile (locatedSpan item))) ->
          Left (maybe (locatedSpan item) id (locatedHeadSpan item),
            name ++ "/" ++ show arity ++ " is a builtin, and a program cannot define it; "
              ++ (if locatedIsDCG item
                    then "a DCG rule adds two arguments, so rename the nonterminal (for example my_" ++ name ++ ")"
                    else "rename the predicate (for example my_" ++ name ++ ")"))
    _ -> Right ()
  where
    isLibrary file = take 5 file == "<std/"

checkBuiltins :: [LocatedTopLevel] -> Either String ()
checkBuiltins = either (\(sp, err) -> Left (spanFile sp ++ ":" ++ show (spanLine sp) ++ ": " ++ err)) Right . builtinClash

isBuiltinKey :: (String, Int) -> Bool
isBuiltinKey ("call", n) = n >= 1
isBuiltinKey (n, a) = isJust (builtinDet n a) || (n, a) `elem` effectKeys
