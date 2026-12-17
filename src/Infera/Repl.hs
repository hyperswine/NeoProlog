{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}

-- | The interactive read-eval-print loop.
module Infera.Repl
  ( runRepl,
    QueryOptions (..),
    runQueries,
    describePred,
    showSignature,
  )
where

import Control.Exception (AsyncException (HeapOverflow), IOException, evaluate, try)
import qualified Control.Exception as CE
import Data.Version (showVersion)
import Paths_infera (version)
import System.Directory (XdgDirectory (XdgState), createDirectoryIfMissing, getXdgDirectory)
import System.FilePath ((</>))
import qualified Control.Monad.Catch as Catch
import Control.Monad.IO.Class (liftIO)
import Data.IORef
import qualified Data.IntMap.Strict as IM
import Data.List (dropWhileEnd, isPrefixOf, nub)
import Data.Text (unpack)
import Infera.Engine
import Infera.Runtime (runEffectQuery, queryEffects, pureQueryMessage)
import Infera.Effects (effectKeys)
import Infera.TermToolkit (toolkitSignatures)
import Infera.Error
import Infera.Infer (inferProgram, builtinDet)
import Infera.Engine.Reference (traceQuery)
import qualified Infera.Trace as Trace
import Infera.Purity (describeViolation, programViolations)
import Infera.Module
import Infera.Program
import Infera.Syntax
import Prettyprinter hiding (SChar)
import Prettyprinter.Render.Terminal
import System.Console.Haskeline
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.IO (BufferMode (LineBuffering), hIsTerminalDevice, hPutStrLn, hSetBuffering, stderr, stdout)
import System.IO.Unsafe (unsafePerformIO)

-- | Colour output only when stdout is a terminal and NO_COLOR is unset.
useColour :: Bool
useColour = unsafePerformIO $ do
  tty <- hIsTerminalDevice stdout
  noColor <- lookupEnv "NO_COLOR"
  return (tty && maybe True null noColor)
{-# NOINLINE useColour #-}

renderDoc :: Doc AnsiStyle -> String
renderDoc doc
  | useColour = unpack (renderStrict (layoutPretty defaultLayoutOptions doc))
  | otherwise = unpack (renderStrict (layoutPretty defaultLayoutOptions (unAnnotate doc)))

docErr :: String -> Doc AnsiStyle
docErr msg = annotate (bold <> color Red) (pretty "Error: ") <> annotate (color Red) (pretty msg)

docInfo :: String -> Doc AnsiStyle
docInfo = annotate (colorDull Cyan) . pretty

docAnswer :: Answer -> Doc AnsiStyle
docAnswer answer
  | null pieces = if answerUndefined answer then undefinedDoc "undefined." else annotate (bold <> color Green) (pretty "true.")
  | answerUndefined answer = hsep (punctuate comma pieces) <+> undefinedDoc "(undefined)"
  | otherwise = hsep (punctuate comma pieces)
  where
    nameOf v = IM.findWithDefault (showVarDefault v) v (answerNames answer)
    bindingDocs =
      [ annotate (color Yellow) (pretty v)
          <+> annotate (colorDull White) (pretty "=")
          <+> annotate (color Cyan) (pretty (showTermWith nameOf t))
      | (v, t) <- answerBindings answer
      ]
    residualDocs = [annotate (color Magenta) (pretty r) | r <- answerResiduals answer]
    undefinedDoc text = annotate (bold <> color Yellow) (pretty text)
    pieces = bindingDocs ++ residualDocs

showSignature :: String -> Signature -> String
showSignature name sig =
  name
    ++ " : "
    ++ unwords (showDet (sigDet sig) : map showArgSpec (sigArgs sig))
    ++ "."

-- | Human-readable description of a predicate's declarations, inferred
-- signature and effective flags.
describePred :: Program -> Pred -> [String]
describePred prog p =
  let (name, _) = predKey p
      declared = ["  declared: " ++ showSignature name s | s <- predDecls p]
      inf = predInferred p
      switch = case sigSwitch inf of
        [] -> ""
        ps -> "   # semidet when argument(s) " ++ unwords (map (show . (+ 1)) ps) ++ " ground"
      inferred = ["  inferred: " ++ showSignature name inf ++ switch]
      flags =
        "  clauses: "
          ++ show (IM.size (predClauses p))
          ++ ", tabled: "
          ++ yesNo (predIsTabled prog p)
          ++ ", indexed: "
          ++ yesNo (predIsIndexed prog p)
          ++ ", recursive: "
          ++ yesNo (predRecursive p)
          ++ ", pure: "
          ++ yesNo (predPure p)
   in (showPredKey (predKey p) : declared) ++ inferred ++ [flags]
  where
    yesNo True = "yes"
    yesNo False = "no"

predNames :: Program -> [String]
predNames prog = nub [fst (predKey p) | p <- programPreds prog]

replComplete :: IORef Program -> CompletionFunc IO
replComplete progRef input@(leftRev, _)
  | ":load " `isPrefixOf` left = completeFilename input
  | otherwise = completeWord Nothing " \t,(.?" completeIdent input
  where
    left = reverse leftRev
    completeIdent word = do
      prog <- readIORef progRef
      let names = nub (predNames prog ++ [":quit", ":q", ":load", ":reload", ":r", ":sig", ":preds", ":trace", ":do", ":help"])
      return [simpleCompletion n | n <- names, word `isPrefixOf` n]

-- | The prompt, after loading the given file and running its queries.
-- History lives in the user's state directory, not the current one.
runRepl :: Maybe FilePath -> IO ()
runRepl start = do
  progRef <- newIORef emptyProgram
  fileRef <- newIORef (Nothing :: Maybe FilePath)
  history <- historyPath
  let settings =
        (defaultSettings :: Settings IO)
          { complete = replComplete progRef,
            historyFile = history
          }
  runInputT settings $ do
    outputStrLn $
      renderDoc $
        annotate (bold <> color Cyan) (pretty ("Infera " ++ showVersion version))
          <> annotate (colorDull White) (pretty " — clauses: ")
          <> annotate (colorDull Yellow) (pretty "color red.")
          <+> annotate (colorDull White) (pretty "queries: ")
          <> annotate (colorDull Yellow) (pretty "color X?")
          <+> annotate (colorDull White) (pretty "declarations: ")
          <> annotate (colorDull Yellow) (pretty "color : semidet (atom: =>).")
    outputStrLn $
      renderDoc $
        annotate
          (colorDull White)
          (pretty "Commands: :load <file>   :reload (:r)   :sig [pred]   :preds   :trace <query>   :quit (:q)   Ctrl+D")
    case start of
      Just file -> handleLine progRef fileRef (":load " ++ file)
      Nothing -> loop progRef fileRef
  where
    prompt = renderDoc (annotate (bold <> color Blue) (pretty "> "))

    loop progRef fileRef = do
      mline <- getInputLine prompt
      case mline of
        Nothing -> outputStrLn (renderDoc (annotate (colorDull Cyan) (pretty "Bye!")))
        Just line -> handleLine progRef fileRef (dropWhileEnd (== ' ') (dropWhile (== ' ') line))

    handleLine progRef fileRef trimmed
      | trimmed `elem` [":quit", ":q"] =
          outputStrLn (renderDoc (annotate (colorDull Cyan) (pretty "Bye!")))
      | trimmed `elem` [":reload", ":r"] = do
          mfile <- liftIO (readIORef fileRef)
          case mfile of
            Nothing -> outputStrLn (renderDoc (docErr "No file loaded yet. Use :load <file> first.")) >> loop progRef fileRef
            Just file -> loadAndReport progRef fileRef file "Reloaded"
      | ":load" `isPrefixOf` trimmed = do
          let raw = dropWhile (== ' ') (drop 5 trimmed)
              file = case raw of
                '"' : rest | not (null rest) && last rest == '"' -> init rest
                _ -> raw
          loadAndReport progRef fileRef file "Loaded"
      | ":preds" == trimmed = do
          prog <- liftIO (readIORef progRef)
          mapM_ (outputStrLn . showPredKey . predKey) (programPreds prog)
          loop progRef fileRef
      | ":sig" `isPrefixOf` trimmed = do
          prog <- liftIO (readIORef progRef)
          let name = dropWhile (== ' ') (drop 4 trimmed)
              selected = [p | p <- programPreds prog, null name || fst (predKey p) == name]
          let builtins = [(n,sig) | (n,sig) <- toolkitSignatures ++
                [(n, Signature (maybe Nondet id (builtinDet n (length sorts))) [ArgSpec sort ModeInOut | sort<-sorts] [])
                  | (n,sorts)<-[("str_concat",[SStr,SStr,SStr]),("str_length",[SStr,SInt]),
                    ("str_chars",[SStr,SList SChar]),("str_atom",[SStr,SAtom]),("str_num",[SStr,SNum]),
                    ("str_upper",[SStr,SStr]),("str_lower",[SStr,SStr]),("str_lines",[SStr,SList SStr]),
                    ("char_code",[SChar,SInt]),("seq",[SList SAny,SAny,SAny])]] ++
                [(n, Signature Det (replicate arity (ArgSpec SAny ModeInOut)) []) | (n,arity)<-effectKeys], null name || n == name]
          if null selected && null builtins
            then outputStrLn (renderDoc (docErr ("no such predicate: " ++ name)))
            else do
              mapM_ (mapM_ (outputStrLn . renderDoc . docInfo) . describePred prog) selected
              mapM_ (\(n,sig) -> outputStrLn (showSignature n sig)) builtins
          loop progRef fileRef
      | ":help" == trimmed = do
          outputStrLn "Clauses end with '.', queries with '?'.  Declarations: name : det (sort: mode) ..."
          outputStrLn ":trace <query?> runs one query with Call/Exit/Redo/Fail/Cut/error events and source positions.\n:do GOAL runs a goal with effects, such as say (wr X) or an io predicate.\n:load FILE, :reload, :sig [NAME], :preds, :quit"
          loop progRef fileRef
      | ":trace " `isPrefixOf` trimmed = do
          case parseQuery (dropWhile (== ' ') (drop 7 trimmed)) of
            Left err -> outputStrLn (renderDoc (docErr err))
            Right query -> do
              prog0 <- liftIO (readIORef progRef)
              prog <- liftIO (preloadFiles prog0 (queryGoals query))
              items <- consumeTrace (outputStrLn . renderDoc . docInfo) (traceQuery prog query)
              renderQuerySummary (summarizeSearch query items)
          loop progRef fileRef
      | trimmed == ":trace" = do
          outputStrLn "Usage: :trace query?"
          loop progRef fileRef
      | ":do " `isPrefixOf` trimmed = do
          let goal = dropWhile (== ' ') (drop 4 trimmed)
          case parseQuery (if not (null goal) && last goal == '?' then goal else goal ++ "?") of
            Left err -> outputStrLn (renderDoc (docErr err))
            Right q -> do
              prog <- liftIO (readIORef progRef)
              renderEffect prog q
          loop progRef fileRef
      | trimmed == ":do" = do
          outputStrLn "Usage: :do goal (it may have effects, as in an io predicate)"
          loop progRef fileRef
      | not (null trimmed) && last trimmed == '?' = do
          case parseQuery trimmed of
            Left err -> outputStrLn (renderDoc (docErr err))
            Right q -> do
              prog0 <- liftIO (readIORef progRef)
              prog <- liftIO (preloadFiles prog0 (queryGoals q))
              renderEntry prog q
          loop progRef fileRef
      | null trimmed = loop progRef fileRef
      | otherwise = do
          case parseClauseText trimmed of
            Left err -> outputStrLn (renderDoc (docErr err))
            Right items -> do
              prog <- liftIO (readIORef progRef)
              let located = either (const []) id (parseLocatedFile "<repl>" trimmed)
                  extended = foldl addItem prog items
                  prog' = inferProgram extended
                    {progSources = Trace.appendSourceMap (progSources extended) located}
              case programViolations prog' of
                ((key, g) : _) -> outputStrLn (renderDoc (docErr ("unsafe-call: " ++ describeViolation prog' key g)))
                [] -> do
                  prog'' <- liftIO (preloadFiles prog' (concat [clauseBody c | TLClause c <- items]))
                  liftIO (writeIORef progRef prog'')
                  outputStrLn (renderDoc (docInfo ("Added " ++ show (length items) ++ " item(s).")))
          loop progRef fileRef

    addItem prog (TLClause c) = addClause c prog
    addItem prog (TLDecl d) = addDecl d prog
    addItem prog _ = prog

    loadAndReport progRef fileRef file verb = do
      res <- liftIO (loadFile file)
      case res of
        Left err -> outputStrLn (renderDoc (docErr err))
        Right (prog, queries) -> do
          liftIO (writeIORef progRef prog)
          liftIO (writeIORef fileRef (Just file))
          let n = sum [IM.size (predClauses p) | p <- programPreds prog]
          outputStrLn (renderDoc (docInfo (verb ++ " " ++ show n ++ " clause(s) from " ++ show file ++ ".")))
          mapM_ (runInlineQuery prog) queries
      loop progRef fileRef

    runInlineQuery prog q = do
      let label =
            annotate (colorDull White) (pretty "> ")
              <> hsep (punctuate comma (map (pretty . showTermWith (queryVarName q)) (queryGoals q)))
      outputStrLn (renderDoc label)
      renderEntry prog q

    -- Running out of memory ends the query, not the session: the error is
    -- reported and the memory is free again for the next one.
    renderEntry prog q = Catch.handle outOfMemory $
      renderQuerySummary $
        if queryEffects prog q then QuerySummary [] [UserError pureQueryMessage] False else solveAll prog q

    -- :do GOAL runs a goal that may have effects, as `infera run` would.
    renderEffect prog q = Catch.handle outOfMemory $ do
      effectResult <- liftIO (runEffectQuery prog q)
      renderQuerySummary (maybe (solveAll prog q) id effectResult)

    outOfMemory e = case e of
      HeapOverflow -> outputStrLn (renderDoc (docErr "out of memory: the query exhausted the heap limit (three quarters of physical memory, or --memory)"))
      other -> Catch.throwM other

    queryVarName q v = maybe (showVarDefault v) id (lookup v [(vid, n) | (n, vid) <- queryNames q])

    renderQuerySummary summary = do
      let answers = summaryAnswers summary
          errors = summaryErrors summary
          exhausted = summaryExhausted summary
      case answers of
        [] -> case errors of
          err : _ -> outputStrLn (renderDoc (docErr (showSolveError err)))
          []
            | exhausted ->
                outputStrLn (renderDoc (annotate (bold <> color Yellow) (pretty "Search depth limit reached; the query was not proven false.")))
            | otherwise -> outputStrLn (renderDoc (annotate (bold <> color Red) (pretty "false.")))
        _ -> do
          mapM_ renderAnswer answers
          case errors of
            [] -> pure ()
            err : _ ->
              outputStrLn (renderDoc (annotate (color Yellow) (pretty ("Some branches raised an error: " ++ showSolveError err))))
          if exhausted
            then outputStrLn (renderDoc (annotate (color Yellow) (pretty "Search depth limit reached; more solutions may exist.")))
            else pure ()

    renderAnswer answer = do
      let output = concatMap renderOutputEvent (answerOutput answer)
      if null output then pure () else outputStr output
      outputStrLn (renderDoc (docAnswer answer))

-- | Where the prompt keeps its history; none when the directory cannot be made.
historyPath :: IO (Maybe FilePath)
historyPath = do
  found <- try $ do
    directory <- getXdgDirectory XdgState "infera"
    createDirectoryIfMissing True directory
    pure (directory </> "history")
  pure (either (\(_ :: IOException) -> Nothing) Just found)

-- | How @infera query@ and @infera trace@ run.
data QueryOptions = QueryOptions
  { -- | Events on stderr ('infera trace').
    qoTrace :: Bool,
    qoJson :: Bool,
    -- | Stop each query after this many answers.
    qoLimit :: Maybe Int
  }

-- | What became of one query.
data Outcome = Outcome
  { outcomeQuery :: Query,
    outcomeSummary :: QuerySummary,
    -- | The answer limit stopped the search; more answers may exist.
    outcomeLimited :: Bool,
    -- | The search did not finish: a fault such as running out of memory.
    outcomeFault :: Maybe String
  }

-- | Run a file's inline queries, or the given goal instead. Answers go to
-- stdout, everything else to stderr. The status follows section 3.1 of the
-- 3.0 plan: with a goal, 0 for an answer, 1 for none or only undefined
-- ones; without, 0 when every query ran; 2 for a load error, a fault or a
-- search stopped by the depth limit.
runQueries :: QueryOptions -> FilePath -> Maybe String -> IO ExitCode
runQueries opts file goal = do
  loaded <- try (loadFile file)
  case loaded of
    Left err -> failWith (show (err :: IOException))
    Right (Left err) -> failWith err
    Right (Right (program, inline)) -> case traverse (parseQuery . asQuery) goal of
      Left err -> failWith err
      Right explicit -> do
        let queries = maybe inline (: []) explicit
        when' (qoTrace opts) (hSetBuffering stderr LineBuffering)
        outcomes <- mapM (one program) queries
        if qoJson opts then putStrLn (outcomesJSON outcomes) else pure ()
        pure (status (maybe False (const True) explicit) outcomes)
  where
    failWith err = hPutStrLn stderr ("Error: " ++ err) >> pure (ExitFailure 2)
    when' c act = if c then act else pure ()
    -- The ? may be left out on the command line.
    asQuery text = case reverse (dropWhileEnd (== ' ') (dropWhile (== ' ') text)) of
      '?' : _ -> text
      '.' : rest -> reverse rest ++ "?"
      other -> reverse other ++ "?"
    labelled = maybe True (const False) goal
    one program query = do
      prepared <- preloadFiles program (queryGoals query)
      when' (labelled && not (qoJson opts)) $ putStrLn (renderDoc (annotate (colorDull White) (pretty ("> " ++ goalText query))))
      outcome <- CE.handle (outOfMemory query) $ do
        (summary, limited) <- solve prepared query
        -- Run the search here, inside the handler.
        _ <- evaluate (length (show summary))
        pure (Outcome query summary limited Nothing)
      if qoJson opts then pure () else report outcome
      pure outcome
    outOfMemory query e = case e of
      HeapOverflow ->
        pure (Outcome query (QuerySummary [] [] False) False (Just "out of memory: the query exhausted the heap limit (three quarters of physical memory, or --memory)"))
      other -> CE.throwIO other
    solve prepared query
      | qoTrace opts = do
          items <- consumeTrace (hPutStrLn stderr) (fst (limited (traceQuery prepared query)))
          pure (summarizeSearch query items, reachedLimit items)
      | queryEffects prepared query = pure (QuerySummary [] [UserError pureQueryMessage] False, False)
      | otherwise = let (items, cut) = limited (solveQuery prepared query) in pure (summarizeSearch query items, cut)
    limited items = case qoLimit opts of
      Nothing -> (items, False)
      Just n -> takeAnswers n items
    reachedLimit items = maybe False (\n -> length [() | Found _ <- items] >= n) (qoLimit opts)
    report outcome = do
      let summary = outcomeSummary outcome
          answers = summaryAnswers summary
      mapM_ showAnswerLine answers
      mapM_ (\err -> hPutStrLn stderr ("Error: " ++ showSolveError err)) (summaryErrors summary)
      mapM_ (\err -> hPutStrLn stderr ("Error: " ++ err)) (outcomeFault outcome)
      if summaryExhausted summary then hPutStrLn stderr "Search depth limit reached; the query is incomplete." else pure ()
      if null answers && null (summaryErrors summary) && not (summaryExhausted summary) && outcomeFault outcome == Nothing
        then putStrLn (renderDoc (annotate (bold <> color Red) (pretty "false.")))
        else pure ()
    showAnswerLine answer = do
      putStr (concatMap renderOutputEvent (answerOutput answer))
      putStrLn (renderDoc (docAnswer answer))
    status explicit outcomes
      | any faulted outcomes = ExitFailure 2
      | not explicit = ExitSuccess
      | any (any (not . answerUndefined) . summaryAnswers . outcomeSummary) outcomes = ExitSuccess
      | otherwise = ExitFailure 1
    faulted o = outcomeFault o /= Nothing || not (null (summaryErrors (outcomeSummary o))) || summaryExhausted (outcomeSummary o)

-- | The items up to and including the nth answer, and whether the nth was
-- reached. Nothing after it is computed.
takeAnswers :: Int -> Search -> (Search, Bool)
takeAnswers n items = go n items
  where
    go _ [] = ([], False)
    go k (item@(Found _) : rest)
      | k <= 1 = ([item], True)
      | otherwise = let (more, cut) = go (k - 1) rest in (item : more, cut)
    go k (item : rest) = let (more, cut) = go k rest in (item : more, cut)

goalText :: Query -> String
goalText q = intercalateComma (map (showTermWith name) (queryGoals q))
  where
    name v = maybe (showVarDefault v) id (lookup v [(vid, n) | (n, vid) <- queryNames q])
    intercalateComma = foldr1' (\a b -> a ++ ", " ++ b)
    foldr1' _ [] = ""
    foldr1' f xs = foldr1 f xs

-- | @infera query --json@: one object for the whole run.
outcomesJSON :: [Outcome] -> String
outcomesJSON outcomes = "{\"queries\":[" ++ commaSep (map outcome outcomes) ++ "]}"
  where
    outcome o =
      let summary = outcomeSummary o
       in "{\"goal\":" ++ jsonText (goalText (outcomeQuery o))
            ++ ",\"answers\":[" ++ commaSep (map answer (summaryAnswers summary)) ++ "]"
            ++ ",\"errors\":[" ++ commaSep (map jsonText (map showSolveError (summaryErrors summary) ++ maybe [] (: []) (outcomeFault o))) ++ "]"
            ++ ",\"limited\":" ++ bool (outcomeLimited o)
            ++ ",\"incomplete\":" ++ bool (summaryExhausted summary) ++ "}"
    answer a =
      let nameOf v = IM.findWithDefault (showVarDefault v) v (answerNames a)
       in "{\"bindings\":{" ++ commaSep [jsonText v ++ ":" ++ jsonText (showTermWith nameOf t) | (v, t) <- answerBindings a] ++ "}"
            ++ ",\"constraints\":[" ++ commaSep (map jsonText (answerResiduals a)) ++ "]"
            ++ ",\"output\":" ++ jsonText (concatMap renderOutputEvent (answerOutput a))
            ++ ",\"undefined\":" ++ bool (answerUndefined a) ++ "}"
    bool b = if b then "true" else "false"
    commaSep = foldr (\x acc -> if null acc then x else x ++ "," ++ acc) ""

jsonText :: String -> String
jsonText s = "\"" ++ concatMap escape s ++ "\""
  where
    escape c = case c of
      '"' -> "\\\""
      '\\' -> "\\\\"
      '\n' -> "\\n"
      '\r' -> "\\r"
      '\t' -> "\\t"
      _ | fromEnum c < 0x20 -> "\\u" ++ hex4 (fromEnum c)
        | otherwise -> [c]
    hex4 n = [hexDigit (n `div` 4096 `mod` 16), hexDigit (n `div` 256 `mod` 16), hexDigit (n `div` 16 `mod` 16), hexDigit (n `mod` 16)]
    hexDigit d = "0123456789abcdef" !! d

-- Consume the event stream as it is generated, retaining only the ordinary
-- result stream required by the existing query summary renderer.
consumeTrace :: Monad m => (String -> m ()) -> Search -> m Search
consumeTrace display = go []
  where
    go results [] = pure (reverse results)
    go results (Traced event : rest) = display (Trace.renderTraceEvent event) >> go results rest
    go results (item : rest) = go (item : results) rest
