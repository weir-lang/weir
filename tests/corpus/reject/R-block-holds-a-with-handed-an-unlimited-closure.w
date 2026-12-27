// corpus.md §5.K.208 R-block-holds-a-with-handed-an-unlimited-closure ❌ R-Residual clause 6: what a `within soft` block hands an op of a handler it installs is code of the block: a closure that performs `Say`, and a callback its function's caller holds to nothing
// The twin of A-block-holds-a-with-whose-op-names-no-limit: the perform, not the clause, is where the limit is asked (decision 16690).
//~ ERROR R-Residual @11
//~ ERROR R-Residual @12
//~ UNCHECKED violation effect-row
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int) -> Int; }
effect Say { tail op say() -> Int; }
handler H for Go { tail go(f: fn() -> Int) { f() } }
handler S for Say { tail say() { 1 } }
fn own[s: Say]() -> Int { within soft { with g = H { g.go(|| -> Int { s.say() }) } } }
fn given(f: fn() -> Int) -> Int { within soft { with g = H { g.go(f) } } }
fn main() -> Int { with s = S { own[s]() +% given(|| -> Int { s.say() }) } }
