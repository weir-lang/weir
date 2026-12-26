// corpus.md §5.K.207 R-residual-handler-given-a-capability-made-inside ❌ R-Residual: `F` is installed over `x`, a handler of `E` that `a` makes itself, and `L` names no effect: the row of what a `with` installs holds the effects of the capabilities it is given, wherever they were made
// Found among generated programs, beside the self-hosted check. `b`, which performs on `x` itself, is within `L`.
//~ ERROR R-Residual @9
//~ UNCHECKED outcome
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = 1 } }
handler F[h: E] for E { tail ping() { h.ping() } }
limit L = names only {};
fn a() -> Int within L { with x = H(0) { with y = F[x] { () } }; 0 }
fn b() -> Int within L { with x = H(0) { x.ping() }; 0 }
fn main() -> Int { a() +% b() }
