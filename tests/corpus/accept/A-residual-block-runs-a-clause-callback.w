// corpus.md §5.K.208 A-residual-block-runs-a-clause-callback ✅ R-Residual: a clause runs its callback in a `within soft` block, and the op declares the callback `within soft`, which every perform holds it to (value 3)
// R-Envelope clause 12: a closure meets an op's parameter by the op's declaration, so the block may run it (R-Residual clause 3). It was R-Residual, asking for the `within soft` already written (backlog L70 item 242).
//~ OUTCOME value 3
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int within soft) -> Int; }
handler H for Go { tail go(f: fn() -> Int within soft) { within soft { f() } } }
fn main() -> Int { with g = H { g.go(|| -> Int { 3 }) } }
