// corpus.md §5.J R-op-result-effect-param-lends ❌ R-Escape, R-Loan: the result of an op that is only its effect's type parameter may be a borrow the op was given
// `Gv` is no trait effect, so R-HandOut clause 7 does not make `gn`'s result unlent: the handler `H` of `Gv<&usize>` knows what `T` is and answers the borrow of `n` itself. `out` returns it past `n`, and `kept` holds it over a write of what it borrows. Unchecked, the borrow-liveness monitor fires where `main` reads it.
//~ ERROR R-Escape @11
//~ ERROR R-Loan @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Gv<T> { tail op gn(n: &usize) -> T; }
handler H for Gv<&usize> { tail gn(n: &usize) { n } }
fn use_<T: copy>(t: T) -> Unit { () }
// --- program ---
fn out<T: copy>[g: Gv<T>]() -> T { let n = 1usize; let w = g.gn(&n); w }
fn kept<T: copy>[g: Gv<T>](m: &mut usize) -> Unit { let w = g.gn(&*m); *m = 2usize; use_<T>(w) }
fn main() -> usize { with g = H { let m = 1usize; kept<&usize>[g](&mut m); let w = out<&usize>[g](); *w } }
