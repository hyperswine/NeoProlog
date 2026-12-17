-- | Infera: a Prolog-inspired logic language with sorts, modes,
-- determinism, indexing, tabling and CLP(Z).
--
-- This module re-exports the public surface and provides 'main'.
module Infera
  ( module Infera.Syntax,
    module Infera.Error,
    module Infera.Diagnostic,
    module Infera.Unify,
    module Infera.Arith,
    module Infera.CLP,
    module Infera.Program,
    module Infera.Purity,
    module Infera.Infer,
    module Infera.Engine,
    module Infera.Module,
    module Infera.Repl,
    main,
  )
where

import Infera.Arith
import Infera.CLP
import Infera.Engine
import Infera.Error
import Infera.Diagnostic
import Infera.Infer
import Infera.Module
import Infera.Program
import Infera.Purity
import Infera.Repl
import Infera.Syntax
import Infera.Unify
import qualified Infera.Command as Command

-- | The command line; see "Infera.Command".
main :: IO ()
main = Command.main
