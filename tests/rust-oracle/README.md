# tests/rust-oracle — Rust's borrow-checker and Miri tests, translated

Each `.weir` file here translates one test of the Rust repository (https://github.com/rust-lang/rust)
at commit `ec65cd52bba13d491ff65c9d218b39753755c84a`, from `tests/ui/{borrowck,nll,moves,span,closures}`
and Miri's `src/tools/miri/tests/{fail,pass}/{stacked_borrows,tree_borrows,both_borrows}`. Its header
names the Rust file, Rust's verdict (`reject` with the error codes, `accept`, Miri's `ub` under the
named aliasing model, or Miri's `pass`), and whether the translation is `faithful` or `adapted`
(with what differs and why it still tests the same aliasing fact). The Rust source is not copied:
the path and commit identify it.

`scripts/rust_oracle.py check` judges every file with `weir check`, then `weir run` and
`weir explore` (checked when accepted, `--unchecked` when rejected), and classes it against Rust's
verdict; `expected.tsv` pins each file's class and rules, and `tests/rust_oracle.rs` fails when one
moves. The gate in Weir holds its own checker to the same rows (`selfhost/gate/oracle.weir`), and the
files it answers otherwise yet are in `tests/cases/self.known`. `skipped.tsv` lists every source test
with no translation and its reason. The classes and findings: docs/research/rust-oracle.md.

Licence: the Rust tests these programs translate are © the Rust Project Developers, dual-licensed
MIT OR Apache-2.0, as this repository is (LICENSE-MIT, LICENSE-APACHE).
