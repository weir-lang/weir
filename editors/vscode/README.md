# Weir for VS Code

Syntax highlighting for `.weir` (surface) and `.w` (Core W) files, and a client for the language
server built into the `weir` binary (`weir lsp`): diagnostics, hover, completion, signature help,
inlay hints (a `let`'s type, a closure's inferred row), go to definition, references, document
highlights and symbols, rename, formatting and quick fixes.

The extension is not published to a marketplace; install it from this directory.

## Requirements

- `weir` on `PATH`, or the setting `weir.server.path` naming the binary (for a checkout:
  `target/release/weir` after `cargo build --release`).
- Node.js with `npm`, to fetch the one dependency (`vscode-languageclient`).

## Install as a package

```sh
cd editors/vscode
npm install
npx vsce package --skip-license   # writes weir-0.1.0.vsix; the licence files are at the repository root
code --install-extension weir-0.1.0.vsix
```

## Install by symlink (while changing the extension)

```sh
cd editors/vscode
npm install
ln -s "$PWD" ~/.vscode/extensions/weir-lang.weir-0.1.0
```

Restart VS Code, or run "Developer: Reload Window". VSCodium reads `~/.vscode-oss/extensions`.

## Settings and commands

- `weir.server.path` (default `weir`): the binary whose `weir lsp` is started.
- "Weir: Restart Language Server": stop and start the server, for instance after rebuilding it.

## The grammar

`syntaxes/weir.tmLanguage.json` carries the keyword and built-in lists of
`editors/nvim/syntax/weir.vim`, which follows the parsers (`src/syntax/`, `src/surface/read/parse.rs` and `src/surface/read/parse/`).
A change to those lists changes both files.
