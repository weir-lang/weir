// corpus.md §5.V A-effect-default-earlier-param ✅ W-TypeArity
// R-effect-default-earlier-param's neighbour: `E<A, B = A>` used as `E<Int>` has `g() -> Int`, so a non-generic handler for `E<Int>` returns an `Int` and a caller of `c.g()` gets one (value 5). The default named by spelling had been rejected here (`expected A, found Int`).
//~ OUTCOME value 5
effect E<A, B = A> { tail op g() -> B; }
handler H(d: Int) for E<Int> { tail g() { self.d } }
fn f[c: E<Int>]() -> Int { c.g() }
fn main() -> Int { with c = H(5) { f[c]() } }
