# Weir in Zed

There is no Zed extension yet. Zed takes a language from an extension that names a tree-sitter
grammar by repository, commit and path, so one would point `[grammars.weir]` in its
`extension.toml` at `editors/tree-sitter-weir` (its `queries/` hold the highlights and locals;
Zed's own `outline.scm` and `brackets.scm` are still to write) and run `weir lsp` for `.weir` and
`.w` files, as `editors/vscode/extension.js` and `editors/helix/languages.toml` do.
