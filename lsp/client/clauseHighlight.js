// clauseHighlight.js — mark a predicate's clauses after "go to definition".
//
// The jump lands on the first clause. VS Code clears its own occurrence
// highlights on such a jump, so the client draws the clauses itself and
// removes them at the next cursor move or edit.
'use strict'

const samePosition = (a, b) => a.line === b.line && a.character === b.character

// `vscode` is passed in so that the logic can be tested without an editor.
// `requestClauses(uri, position)` resolves to the ranges of the clauses.
function createClauseHighlight(vscode, requestClauses) {
  const { window, workspace } = vscode
  const colour = name => new vscode.ThemeColor(name)
  const decoration = window.createTextEditorDecorationType({
    isWholeLine: true,
    backgroundColor: colour('editor.wordHighlightBackground'),
    overviewRulerColor: colour('editorOverviewRuler.wordHighlightForeground'),
    overviewRulerLane: vscode.OverviewRulerLane.Center
  })
  let target = null // where the last definition request pointed
  let shown = null // { editor, position, ranges } while clauses are marked

  function clear() {
    if (!shown) return
    shown.editor.setDecorations(decoration, [])
    shown = null
  }

  async function landed(editor) {
    if (!target || editor.document.uri.toString() !== target.uri.toString()
      || !samePosition(editor.selection.active, target.position)) return
    const { uri, position } = target
    target = null
    clear()
    const current = { editor, position, ranges: [] }
    shown = current
    const version = editor.document.version
    const ranges = await requestClauses(uri, position)
    // The cursor may have moved, or the text changed, during the request.
    if (shown !== current || editor.document.version !== version) return
    current.ranges = ranges
    editor.setDecorations(decoration, ranges)
  }

  const subscriptions = [
    decoration,
    window.onDidChangeTextEditorSelection(event => {
      if (shown && shown.editor === event.textEditor
        && !samePosition(event.textEditor.selection.active, shown.position)) clear()
      // A jump is reported as a command, unlike a click or an arrow key.
      if (event.kind === vscode.TextEditorSelectionChangeKind.Command) return landed(event.textEditor)
    }),
    // A jump into another file can open an editor already at the target.
    window.onDidChangeActiveTextEditor(editor => editor && landed(editor)),
    workspace.onDidChangeTextDocument(event => {
      if (shown && event.contentChanges.length && event.document === shown.editor.document) clear()
    })
  ]

  return {
    // Language-client middleware: remember where the definition is.
    async provideDefinition(document, position, token, next) {
      const result = await next(document, position, token)
      const first = Array.isArray(result) ? result[0] : result
      target = first && first.range ? { uri: first.uri, position: first.range.start } : null
      return result
    },
    marked: () => (shown ? shown.ranges : []),
    dispose() {
      clear()
      for (const s of subscriptions) s.dispose()
    }
  }
}

module.exports = { createClauseHighlight }
