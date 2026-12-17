# tree-sitter-weir

A [tree-sitter](https://tree-sitter.github.io/) grammar for surface Weir (`.weir` files), with
highlight, locals, indent and text-object queries. Core W (`.w`) is a different syntax and has no
grammar here.

The reference parser is `src/surface/read/parse.rs` with `src/surface/read/parse/`, and `docs/surface.md` §2–§5 is its grammar; this
grammar follows them. It accepts a few programs weir rejects as `S-Parse`, `S-Name` or `S-Test` (a
region parameter with a bound, a `#[test]` on an item that is no function, a second `within` after
an item's return type that ends in a `fn` type, which it gives the item, `within` on an extern), and
parses every program in the repository weir parses (`just tree-sitter` below). Its `src/` (`parser.c`
and the rest of what `tree-sitter generate` writes) is committed, as tree-sitter grammars
conventionally are, beside the hand-written `src/scanner.c` (string text, nested block comments and
`&out`).

| Path | What |
|---|---|
| `grammar.js` | the grammar |
| `src/scanner.c` | the external scanner |
| `queries/highlights.scm` | highlighting; capture names are Helix's scopes, which other hosts map by dotted prefix |
| `queries/locals.scm` | scopes, definitions and references |
| `queries/indents.scm`, `queries/textobjects.scm` | Helix's indent and text-object queries |
| `test/corpus/*.txt` | `tree-sitter test` cases, one file per construct family |

## Checking it

`just tree-sitter` (from the repository root; it needs the `tree-sitter` CLI, 0.25 or later, and a
C compiler) regenerates `src/`, runs `tree-sitter test`, then parses every tracked `.weir` file and
every program of `docs/tutorial.md` and `docs/reference.md`, and fails on any `ERROR` or `MISSING`
node. It skips `spikes/` (snapshots, spikes/README.md) and each file with a `//~ ERROR S-Parse`
annotation, whose syntax weir rejects too. Commit the regenerated `src/` with the change to
`grammar.js` that moved it.

A change to the surface syntax changes this grammar in the same commit, and its keywords join the
lists kept in sync with `editors/nvim/syntax/weir.vim` and `playground/web/highlight.js`
(`tests/spec.rs` `highlighters_agree` checks `queries/highlights.scm` against them).

## Editors

- **Helix**: `editors/helix/languages.toml` has the `[[grammar]]` entry; set its `source.path` to
  this directory in your checkout, run `hx --grammar build`, and link the queries:
  `ln -s <checkout>/editors/tree-sitter-weir/queries ~/.config/helix/runtime/queries/weir`.
- **Neovim** (nvim-treesitter): register a parser named `weir` whose source is this directory
  (files `src/parser.c` and `src/scanner.c`) for filetype `weir`, and put `queries/` on the
  runtimepath as `queries/weir/`. `editors/nvim/` keeps its Vim syntax for `.w` files.
- **Zed**: see `editors/zed/README.md`.
