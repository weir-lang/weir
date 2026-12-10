// Starts `weir lsp` for `.weir` and `.w` documents and stops it with the extension.
const vscode = require("vscode");
const { LanguageClient, TransportKind } = require("vscode-languageclient/node");

let client;

function start() {
  const command = vscode.workspace.getConfiguration("weir").get("server.path") || "weir";
  const server = { command, args: ["lsp"], transport: TransportKind.stdio };
  client = new LanguageClient(
    "weir",
    "Weir",
    { run: server, debug: server },
    { documentSelector: [{ scheme: "file", language: "weir" }] },
  );
  return client.start().catch((err) => {
    vscode.window.showErrorMessage(
      `weir: could not start \`${command} lsp\` (${err.message}); set "weir.server.path" to the weir binary`,
    );
  });
}

function stop() {
  const stopping = client ? client.stop() : undefined;
  client = undefined;
  return stopping;
}

function activate(context) {
  context.subscriptions.push(
    vscode.commands.registerCommand("weir.restartServer", async () => {
      await stop();
      await start();
    }),
    vscode.workspace.onDidChangeConfiguration(async (e) => {
      if (e.affectsConfiguration("weir.server.path")) {
        await stop();
        await start();
      }
    }),
  );
  return start();
}

module.exports = { activate, deactivate: stop };
