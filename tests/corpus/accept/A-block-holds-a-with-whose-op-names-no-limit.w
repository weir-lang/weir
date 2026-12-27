// corpus.md §5.K.208 A-block-holds-a-with-whose-op-names-no-limit ✅ R-Residual clause 6: a `within soft` block installs a handler whose clause runs its callback, which the op declares without a limit; the closure each perform supplies is charged there, one of the block's own and one its function's caller holds within `soft` (value 3)
// The clause's `f` was reported by name, though no closure reaches it but those (decision 16690).
//~ OUTCOME value 3
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int) -> Int; }
handler H for Go { tail go(f: fn() -> Int) { f() } }
fn h(p: fn() -> Int within soft) -> Int { within soft { with g = H { g.go(p) +% g.go(|| -> Int { 2 }) } } }
fn main() -> Int { h(|| -> Int { 1 }) }
