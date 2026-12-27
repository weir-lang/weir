// corpus.md §5.K.208 A-residual-block-holds-a-with-that-runs-its-callback ✅ R-Residual: a `within soft` block installs a handler whose clause runs its callback parameter `f`, which the op declares `within soft`, beside a parameter of the block's function of that name (value 5)
// The clause's `f` left the `with` as a callback of the block's own code, held to nothing: R-Residual, asking for a limit on a parameter `main` has not (nine `carrier-*-op-env-*` rows, backlog L70 item 242). It is judged by its op's declaration there as in the clause (R-Residual clause 3).
//~ OUTCOME value 5
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int within soft) -> Int; }
handler H for Go { tail go(f: fn() -> Int) { f() } }
fn k(f: fn() -> Int) -> Int { let n = within soft { with g = H { g.go(|| -> Int { 2 }) } }; n +% f() }
fn main() -> Int { within soft { with g = H { g.go(|| -> Int { 1 }) } } +% k(|| -> Int { 2 }) }
