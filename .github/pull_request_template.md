## What and why

<!-- What changes, and why. For a change to what the checker accepts or a monitor catches: the decision it makes, which a maintainer numbers when it lands (CONTRIBUTING.md invariant 3). A change to the design (a rule, a construct, syntax, a std interface) links the issue where it was agreed. -->

## Checklist

- [ ] `just quick`, `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings` pass, and so do the suites this touches (`cargo test --test native` for the compiler, `cargo test --test lsp` for the language server). Without clang, say so: `cargo test --test corpus --test surface --test spec` is the least, and CI runs the rest.
- [ ] A rule or monitor change lands with corpus cases (accept, and reject naming its exact (rule, line) set; `//~ UNCHECKED violation <monitor>` for a run-time property), and `docs/corpus.md` is regenerated (`WEIR_BLESS=1 cargo test --test spec`).
- [ ] The spec moved with the code: `docs/design.md` (motivation), `docs/core.md` (rule text, same `R-Name` everywhere), and on syntax changes `docs/surface.md` or `docs/syntax.md`, the editor and playground highlighters and `src/print.rs`.
- [ ] Every program the change affects is migrated (corpus, `tests/surface/`, `examples/`, docs/tutorial.md and docs/core-examples.md, whose outputs `cargo test --test examples` checks).
- [ ] No soundness claim rests on the change alone: if it widens what the checker accepts, the generator, mutation fuzzer or a corpus case exercises the new programs.
- [ ] I have read the whole change and can answer for it in review, whatever wrote it (CONTRIBUTING.md "How this project is built").
