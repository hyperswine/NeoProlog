'use strict'

const fs = require('fs')
const path = require('path')

// Keep in agreement with Infera.Module.resolveFile and Infera.Standard: an
// import names a standard module ("std/dcg") or a file relative to the
// importing file, without its extension ("./lib/shapes"). The namespace is the
// last part of the path, or the name after `as`.

/** The file an import refers to, or null for a standard module. */
function resolveImport(fromFile, ref) {
  if (!(ref.startsWith('./') || ref.startsWith('../'))) return null
  const base = path.resolve(path.dirname(fromFile), ref)
  for (const ext of ['.infera', '.nprolog']) {
    try { if (fs.statSync(base + ext).isFile()) return base + ext } catch {}
  }
  return base + '.infera'
}

function namespaceOf(ref, as) {
  return as || ref.split('/').pop()
}

module.exports = { resolveImport, namespaceOf }
