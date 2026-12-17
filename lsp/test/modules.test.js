'use strict'

const test = require('node:test')
const assert = require('node:assert/strict')
const fs = require('fs')
const os = require('os')
const path = require('path')
const { resolveImport, namespaceOf } = require('../server/modules')

test('imports resolve relative to the importing file, .infera before .nprolog', t => {
  const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'infera-modules-')))
  t.after(() => fs.rmSync(root, { recursive: true, force: true }))
  fs.mkdirSync(path.join(root, 'lib'))
  const from = path.join(root, 'lib', 'main.infera')
  fs.writeFileSync(path.join(root, 'old.nprolog'), '')
  assert.equal(resolveImport(from, '../old'), path.join(root, 'old.nprolog'))
  fs.writeFileSync(path.join(root, 'old.infera'), '')
  assert.equal(resolveImport(from, '../old'), path.join(root, 'old.infera'))
  assert.equal(resolveImport(from, './missing'), path.join(root, 'lib', 'missing.infera'))
  assert.equal(resolveImport(from, 'std/dcg'), null)
})

test('the namespace is the last part of the path unless named', () => {
  assert.equal(namespaceOf('std/dcg'), 'dcg')
  assert.equal(namespaceOf('./lib/shapes'), 'shapes')
  assert.equal(namespaceOf('./lib/shapes', 'sh'), 'sh')
})
