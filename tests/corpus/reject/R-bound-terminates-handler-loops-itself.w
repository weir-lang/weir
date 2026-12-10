// corpus.md §5.K.72 R-bound-terminates-handler-loops-itself ❌ R-Bound: R-bound-terminates-through-handler with `Wrap`'s clause looping after `c.read()`: `g` cannot narrow its way out, so it does not infer `terminates` for `c`, and `main`'s looping `Spin` is not blamed
// Kills `src/check/index.rs:2016:9: replace Reach::diverges -> bool with false`. `Wrap`'s own clause diverges (R-NoAmbient clause 1), so its instance's `terminates` fact is fixed besides `c`'s: R-Bound at `g`'s `h[w]()` alone. Without the fixed cause `g` inferred `c: terminates`, and `main`'s supply of `Spin` was R-Bound too. No monitor watches termination: the unchecked run loops.
//~ ERROR R-Bound @9
//~ UNCHECKED inconclusive fuel
effect Rd { tail op read() -> Int; }
handler Spin for Rd { tail read() { loop {} } }
handler Wrap[c: Rd] for Rd { tail read() { let x = c.read(); loop {} } }
pub fn h[c: Rd terminates]() -> Int { c.read() }
fn g[c: Rd]() -> Int { with w = Wrap[c] { h[w]() } }
fn main() -> Int { with s = Spin { g[s]() } }
