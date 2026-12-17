{-# LANGUAGE PartialTypeSignatures #-}
{-# OPTIONS_GHC -Wno-partial-type-signatures #-}
-- | The command line: one parser for every command, and the exit statuses
-- that 3.x promises (docs/2026-12-17-V3-PLAN.md, section 3.1).
--
-- > 0  success: main finished, the goal has an answer, or no errors
-- > 1  a negative result: main failed, no answer, or check found errors
-- > 2  no result: wrong usage, an unreadable file, a program that does not
-- >    load, a fault, or a search stopped by a limit
-- > N  halt N
module Infera.Command (main) where

import qualified Control.Exception as CE
import Control.Monad (forM_, unless, when)
import Data.Char (isDigit, toLower)
import Data.List (find, isPrefixOf, isSuffixOf)
import Data.Version (showVersion)
import Data.Word (Word64)
import Infera.Diagnostic
import Infera.Module (hasOldExtension, oldExtensionMessage, registerModule)
import Infera.Repl (QueryOptions (..), runQueries, runRepl)
import Infera.Runtime (runProgram)
import Paths_infera (version)
import System.Directory (doesFileExist, getPermissions, readable)
import System.Environment (getArgs, setEnv, unsetEnv)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStr, hPutStrLn, stderr)
import Text.Read (readMaybe)

foreign import ccall unsafe "infera_cap_heap" capHeap :: IO ()

foreign import ccall unsafe "infera_set_heap_limit" setHeapLimit :: Word64 -> IO ()

-- ─── COMMANDS ────────────────────────────────────────────────────────────────

data Command = Command
  { commandName :: String,
    commandUsage :: String,
    commandSummary :: String,
    -- | The options it accepts, without their dashes.
    commandOptions :: [String],
    commandDetail :: [String]
  }

commands :: [Command]
commands =
  [ Command "run" "infera run [OPTIONS] FILE [ARGS...]" "run main; everything after FILE goes to the program"
      ["memory", "max-depth"]
      [ "Calls main with ARGS as a list of strings. Options go before FILE.",
        "Exit status: 0 when main finishes, 1 when it fails, 2 on a fault,",
        "N after halt N."
      ],
    Command "query" "infera query [OPTIONS] FILE [GOAL]" "run the file's queries, or GOAL"
      ["json", "limit", "memory", "max-depth"]
      [ "GOAL is one query, such as 'path a X'; the closing ? may be left out.",
        "Answers go to stdout, errors and warnings to stderr.",
        "",
        "  --json       print the results as one JSON object",
        "  --limit N    stop each query after N answers",
        "",
        "Exit status with GOAL: 0 when it has an answer, 1 when it has none or",
        "only undefined ones, 2 on a fault or a limit. Without GOAL: 0 when",
        "every query ran, whatever it answered, 2 otherwise."
      ],
    Command "check" "infera check [--json] FILE..." "report diagnostics; runs nothing"
      ["json", "stdin", "buffer"]
      [ "Exit status: 0 when there are no errors, 1 when there are, 2 when a",
        "file cannot be read.",
        "",
        "  --json                       print diagnostics and predicates as JSON",
        "  --stdin PATH                 check the source on stdin as PATH",
        "  --buffer SOURCE SNAPSHOT     with --stdin: read SOURCE from SNAPSHOT"
      ],
    Command "trace" "infera trace [OPTIONS] FILE [GOAL]" "like query, with events on stderr"
      ["limit", "memory", "max-depth"]
      [ "Every Call, Exit, Redo, Fail and Cut goes to stderr with its source",
        "location and the calls around it. Answers and exit status as in query."
      ],
    Command "repl" "infera repl [OPTIONS] [FILE]" "the interactive prompt"
      ["memory", "max-depth"]
      [ "Loads FILE and runs its queries first. Type :help at the prompt.",
        "History is kept in $XDG_STATE_HOME/infera (~/.local/state/infera)."
      ],
    Command "help" "infera help [COMMAND]" "this summary, or one command's options" [] []
  ]

commonDetail :: [String]
commonDetail =
  [ "",
    "  --memory SIZE    heap limit, such as 512M or 4G (default: 3/4 of memory)",
    "  --max-depth N    stop searches deeper than N calls; reported as a limit"
  ]

overview :: String
overview =
  unlines $
    [ "Usage: infera COMMAND [OPTIONS] ...",
      "",
      "Commands:"
    ]
      ++ [ "  " ++ pad 30 (drop (length "infera ") (commandUsage c)) ++ commandSummary c
         | c <- commands
         ]
      ++ [ "",
           "Options:",
           "  --version                     print the version",
           "  --help, -h                    show help; after a command, that command's",
           "",
           "Exit status: 0 success, 1 a negative result, 2 no result (wrong usage,",
           "a file that cannot be read or loaded, a fault, a limit), N after halt N.",
           "Run 'infera help COMMAND' for a command's options."
         ]
  where
    pad n s = s ++ replicate (max 1 (n - length s)) ' '

commandHelp :: Command -> String
commandHelp c =
  unlines $
    ["Usage: " ++ commandUsage c, "", capitalise (commandSummary c) ++ "."]
      ++ (if null (commandDetail c) then [] else "" : commandDetail c)
      ++ (if "memory" `elem` commandOptions c then commonDetail else [])
  where
    capitalise (x : xs) = toUpperAscii x : xs
    capitalise [] = []
    toUpperAscii ch = if ch >= 'a' && ch <= 'z' then toEnum (fromEnum ch - 32) else ch

-- ─── OPTIONS ─────────────────────────────────────────────────────────────────

data Options = Options
  { optJson :: Bool,
    optLimit :: Maybe Int,
    optMemory :: Maybe Word64,
    optMaxDepth :: Maybe Int,
    optStdin :: Maybe FilePath,
    optBuffers :: [(FilePath, FilePath)],
    optHelp :: Bool
  }

noOptions :: Options
noOptions = Options False Nothing Nothing Nothing Nothing [] False

-- | Options may come before or after the other arguments. With
-- @restAfterFirst@ (for @run@) everything after the first argument that is
-- not an option is left alone, because it belongs to the program.
parseOptions :: Command -> Bool -> [String] -> Either String (Options, [String])
parseOptions command restAfterFirst = go noOptions []
  where
    allowed name = name `elem` commandOptions command || name == "help"
    go opts done args = case args of
      [] -> Right (opts, reverse done)
      "--" : rest -> Right (opts, reverse done ++ rest)
      arg : rest
        | restAfterFirst && not (null done) -> Right (opts, reverse done ++ arg : rest)
        | arg == "-h" -> go opts {optHelp = True} done rest
        | "--" `isPrefixOf` arg -> do
            let (name, inline) = break (== '=') (drop 2 arg)
                given = if null inline then Nothing else Just (drop 1 inline)
            unless (allowed name) $ Left ("unknown option " ++ arg)
            option opts done name given rest
        | "-" `isPrefixOf` arg && arg /= "-" -> Left ("unknown option " ++ arg)
        | otherwise -> go opts (arg : done) rest
    -- One value: after '=' or as the next argument.
    value name given rest = case (given, rest) of
      (Just v, _) -> Right (v, rest)
      (Nothing, v : more) | not ("--" `isPrefixOf` v) -> Right (v, more)
      _ -> Left ("--" ++ name ++ " needs a value")
    flag name given = maybe (Right ()) (const (Left ("--" ++ name ++ " takes no value"))) given
    option opts done name given rest = case name of
      "help" -> flag name given >> go opts {optHelp = True} done rest
      "json" -> flag name given >> go opts {optJson = True} done rest
      "limit" -> do
        (v, more) <- value name given rest
        n <- positive name v
        go opts {optLimit = Just n} done more
      "max-depth" -> do
        (v, more) <- value name given rest
        n <- positive name v
        go opts {optMaxDepth = Just n} done more
      "memory" -> do
        (v, more) <- value name given rest
        bytes <- maybe (Left ("--memory: not a size: " ++ v ++ " (use a number with K, M, G or T)")) Right (parseSize v)
        go opts {optMemory = Just bytes} done more
      "stdin" -> do
        (v, more) <- value name given rest
        go opts {optStdin = Just v} done more
      "buffer" -> case (given, rest) of
        (Nothing, source : snapshot : more) -> go opts {optBuffers = optBuffers opts ++ [(source, snapshot)]} done more
        _ -> Left "--buffer needs SOURCE and SNAPSHOT"
      _ -> Left ("unknown option --" ++ name)
    positive name v = case readMaybe v of
      Just n | n > 0 -> Right n
      _ -> Left ("--" ++ name ++ " needs a positive whole number, not " ++ v)

-- | @512M@, @4G@, @4GB@, @4GiB@, @1048576@. Units are powers of 1024.
parseSize :: String -> Maybe Word64
parseSize text = case span isDigit text of
  ("", _) -> Nothing
  (digits, unit) -> do
    scale <- lookup (map toLower (stripB unit)) [("", 1), ("k", 2 ^ (10 :: Int)), ("m", 2 ^ (20 :: Int)), ("g", 2 ^ (30 :: Int)), ("t", 2 ^ (40 :: Int))]
    let bytes = read digits * scale :: Integer
    if bytes <= 0 || bytes > fromIntegral (maxBound :: Word64) then Nothing else Just (fromInteger bytes)
  where
    stripB u
      | "ib" `isSuffixOf` map toLower u = take (length u - 2) u
      | "b" `isSuffixOf` map toLower u && length u > 1 = init u
      | otherwise = u

-- ─── MAIN ────────────────────────────────────────────────────────────────────

main :: IO ()
main = do
  args <- getArgs
  case args of
    [] -> usageError Nothing "no command given"
    ["--version"] -> putStrLn ("infera " ++ showVersion version)
    arg : rest
      | arg `elem` ["help", "--help", "-h"] -> help rest
      | arg == "--trace" -> usageError Nothing "--trace is now a command: infera trace FILE [GOAL]"
      -- Modules registered by hash go in step 3 of the 3.0 plan; until then
      -- reg keeps working, but is no longer listed.
      | arg == "reg" -> register rest
      | Just command <- find ((== arg) . commandName) commands ->
          case parseOptions command (arg == "run") rest of
            Left problem -> usageError (Just command) problem
            Right (opts, positional)
              | optHelp opts -> putStr (commandHelp command)
              | otherwise -> dispatch command opts positional
      | sourceName arg ->
          usageError Nothing ("'" ++ arg ++ "' is not a command. To run its queries: infera query " ++ arg ++ "; for the prompt: infera repl " ++ arg)
      | otherwise -> usageError Nothing ("unknown command '" ++ arg ++ "'")
  where
    sourceName arg = any (`isSuffixOf` arg) [".infera", ".nprolog"]

help :: [String] -> IO ()
help args = case args of
  [] -> putStr overview
  [name] | Just command <- find ((== name) . commandName) commands -> putStr (commandHelp command)
  [name] -> usageError Nothing ("no command named '" ++ name ++ "'")
  _ -> usageError (find ((== "help") . commandName) commands) "help takes one command"

-- | Wrong usage: the problem and where to read more, on stderr, status 2.
usageError :: Maybe Command -> String -> IO a
usageError command problem = do
  hPutStrLn stderr ("infera: " ++ problem)
  hPutStrLn stderr $ case command of
    Just c -> "Usage: " ++ commandUsage c ++ "\nRun 'infera help " ++ commandName c ++ "' for more."
    Nothing -> "Run 'infera help' for the commands."
  exitWith (ExitFailure 2)

dispatch :: Command -> Options -> [String] -> IO ()
dispatch command opts positional = do
  applyLimits opts
  case (commandName command, positional) of
    ("run", file : programArgs) -> readableOrExit file >> warnOldExtension file >> runProgram file programArgs
    ("run", []) -> usageError (Just command) "run needs a FILE"
    ("query", file : goal) | length goal <= 1 -> queries False file goal
    ("trace", file : goal) | length goal <= 1 -> queries True file goal
    (name, []) | name `elem` ["query", "trace"] -> usageError (Just command) (name ++ " needs a FILE")
    (name, _) | name `elem` ["query", "trace"] -> usageError (Just command) "one GOAL at most; quote it, as in 'path a X'"
    ("check", files) -> check command opts files
    ("repl", []) -> runRepl Nothing
    ("repl", [file]) -> warnOldExtension file >> runRepl (Just file)
    ("repl", _) -> usageError (Just command) "repl takes one FILE at most"
    ("help", rest) -> help rest
    _ -> usageError (Just command) "unexpected arguments"
  where
    queries tracing file goal = do
      readableOrExit file
      warnOldExtension file
      status <- runQueries (QueryOptions tracing (optJson opts) (optLimit opts)) file (case goal of [g] -> Just g; _ -> Nothing)
      exitWith status

-- | The heap limit and the search depth apply to the whole process, so they
-- are set before anything runs. The engine reads the depth from
-- INFERA_MAX_DEPTH; the command sets or clears it, so only --max-depth counts.
applyLimits :: Options -> IO ()
applyLimits opts = do
  maybe capHeap setHeapLimit (optMemory opts)
  maybe (unsetEnv "INFERA_MAX_DEPTH") (setEnv "INFERA_MAX_DEPTH" . show) (optMaxDepth opts)

-- | A file that cannot be read is a usage problem, status 2.
readableOrExit :: FilePath -> IO ()
readableOrExit file = do
  ok <- canRead file
  unless ok $ do
    hPutStrLn stderr ("infera: cannot read " ++ file)
    exitWith (ExitFailure 2)

canRead :: FilePath -> IO Bool
canRead file = do
  exists <- doesFileExist file
  if not exists then pure False else either (const False) readable <$> (CE.try (getPermissions file) :: IO (Either CE.IOException _))

-- | 'check' reports this as a diagnostic; the commands that run a file say
-- it on stderr, so a program's output is unchanged.
warnOldExtension :: FilePath -> IO ()
warnOldExtension file
  | hasOldExtension file = hPutStrLn stderr (file ++ ": warning: " ++ oldExtensionMessage)
  | otherwise = pure ()

register :: [FilePath] -> IO ()
register paths = do
  when (null paths) $ usageError Nothing "reg needs a FILE"
  mapM_ readableOrExit paths
  mapM_ registerModule paths

-- ─── CHECK ───────────────────────────────────────────────────────────────────

check :: Command -> Options -> [FilePath] -> IO ()
check command opts files = case (optStdin opts, files) of
  (Just path, []) -> checkBuffer (optJson opts) path (optBuffers opts)
  (Just _, _) -> usageError (Just command) "--stdin checks one buffer; give no other FILE"
  (Nothing, []) -> usageError (Just command) "check needs a FILE"
  (Nothing, _)
    | not (null (optBuffers opts)) -> usageError (Just command) "--buffer only goes with --stdin"
    | otherwise -> do
        mapM_ readableOrExit files
        reports <- mapM checkFileReport files
        reportDiagnostics (optJson opts) files (concatMap fst reports) (concatMap snd reports)

-- | Read the active buffer from stdin and optional dependency snapshots from
-- temporary files. Snapshot paths never replace source identities in reports.
checkBuffer :: Bool -> FilePath -> [(FilePath, FilePath)] -> IO ()
checkBuffer json path buffers = do
  input <- CE.try $ do
    src <- getContents >>= strict
    dependencies <- mapM (\(original, snapshot) -> do
      contents <- readFile snapshot >>= strict
      pure (original, contents)) buffers
    pure (src, dependencies)
  case input of
    Left ex -> do
      hPutStrLn stderr ("infera: " ++ show (ex :: CE.IOException))
      exitWith (ExitFailure 2)
    Right (src, dependencies) -> do
      (diagnostics, facts) <- checkSourceReport path src dependencies
      reportDiagnostics json [path] diagnostics facts
  where
    strict s = length s `seq` pure s

reportDiagnostics :: Bool -> [FilePath] -> [Diagnostic] -> [PredicateFact] -> IO ()
reportDiagnostics json paths diagnostics facts = do
  let failed = any ((== Error) . diagnosticSeverity) diagnostics
  if json
    then putStrLn (reportJSON diagnostics facts)
    else do
      hPutStr stderr (concatMap ((++ "\n") . renderDiagnostic) diagnostics)
      unless failed $ putStr (concatMap (++ ": ok\n") paths)
  when failed $ exitWith (ExitFailure 1)
