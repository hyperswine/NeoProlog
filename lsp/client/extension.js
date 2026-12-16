// extension.js — VS Code client for the Infera language server.
'use strict'

const path = require('path')
const vscode = require('vscode')
const { LanguageClient, TransportKind } = require('vscode-languageclient/node')
const { createClauseHighlight } = require('./clauseHighlight')

const { workspace } = vscode

let client

function activate(context) {
  const serverModule = context.asAbsolutePath(path.join('server', 'server.js'))
  const serverOptions = {
    run: { module: serverModule, transport: TransportKind.ipc },
    debug: { module: serverModule, transport: TransportKind.ipc, options: { execArgv: ['--nolazy', '--inspect=6009'] } }
  }
  const clauses = createClauseHighlight(vscode, async (uri, position) => {
    const ranges = await client.sendRequest('infera/clauses', {
      textDocument: { uri: client.code2ProtocolConverter.asUri(uri) },
      position: client.code2ProtocolConverter.asPosition(position)
    })
    return ranges.map(range => client.protocol2CodeConverter.asRange(range))
  })
  context.subscriptions.push(clauses)
  const clientOptions = {
    middleware: { provideDefinition: clauses.provideDefinition },
    documentSelector: [{ scheme: 'file', language: 'infera' }],
    synchronize: {
      configurationSection: 'infera',
      fileEvents: [
        workspace.createFileSystemWatcher('**/{neoprolog,infera,nprolog}.conf'),
        workspace.createFileSystemWatcher('**/*.{nprolog,infera}')
      ]
    }
  }
  client = new LanguageClient('infera', 'Infera Language Server', serverOptions, clientOptions)
  client.start()
  return { markedClauses: clauses.marked }
}

function deactivate() {
  return client ? client.stop() : undefined
}

module.exports = { activate, deactivate }
