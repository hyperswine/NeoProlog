'use strict'

const test = require('node:test')
const assert = require('node:assert/strict')
const { createClauseHighlight } = require('../client/clauseHighlight')

const COMMAND = 3, MOUSE = 2
const at = (line, character) => ({ line, character })

function setup(requestClauses = async () => ['clause 1', 'clause 2']) {
  const on = {}
  const listen = name => handler => { on[name] = handler; return { dispose() {} } }
  const vscode = {
    ThemeColor: class {}, OverviewRulerLane: { Center: 2 }, TextEditorSelectionChangeKind: { Command: COMMAND },
    window: {
      createTextEditorDecorationType: () => ({ dispose() {} }),
      onDidChangeTextEditorSelection: listen('selection'),
      onDidChangeActiveTextEditor: listen('active')
    },
    workspace: { onDidChangeTextDocument: listen('edit') }
  }
  const editor = { document: { uri: 'file:///a', version: 1 }, selection: { active: at(9, 0) }, drawn: [],
    setDecorations(_, ranges) { this.drawn = ranges } }
  const highlight = createClauseHighlight(vscode, requestClauses)
  return {
    on, editor, highlight,
    define: result => highlight.provideDefinition({}, at(9, 0), null, async () => result),
    move(position, kind) { editor.selection.active = position; return on.selection({ textEditor: editor, kind }) }
  }
}
const target = [{ uri: 'file:///a', range: { start: at(2, 0) } }]

test('a jump marks the clauses until the cursor moves', async () => {
  const { define, move, editor } = setup()
  assert.equal(await define(target), target)
  await move(at(2, 0), COMMAND)
  assert.deepEqual(editor.drawn, ['clause 1', 'clause 2'])
  await move(at(2, 1), COMMAND)
  assert.deepEqual(editor.drawn, [])
})

test('an editor opened at the target is marked, and an edit clears it', async () => {
  const { define, on, editor } = setup()
  await define(target)
  editor.selection.active = at(2, 0)
  await on.active(editor)
  assert.equal(editor.drawn.length, 2)
  on.edit({ document: editor.document, contentChanges: [{}] })
  assert.deepEqual(editor.drawn, [])
})

test('clicks, other positions and late answers mark nothing', async () => {
  let answer
  const { define, move, editor } = setup(() => new Promise(resolve => { answer = resolve }))
  await define(target)
  await move(at(2, 0), MOUSE)
  await move(at(3, 0), COMMAND)
  assert.equal(answer, undefined)
  const landing = move(at(2, 0), COMMAND)
  move(at(5, 0), MOUSE)
  answer(['clause 1'])
  await landing
  assert.deepEqual(editor.drawn, [])
})
