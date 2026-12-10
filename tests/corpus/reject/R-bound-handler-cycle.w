// corpus.md §5.K.17 R-bound-handler-cycle ❌ R-Bound

// `handler H[c: Q](n: Int) for P shared { once a() cont k { c.q(); f(self.n - 1); resume k(()) } }`, where `fn f(n: Int)` installs `with x = Once { with h = H[x](n) { h.a() } }` while `n > 0`: `H` and `f` are one call-graph component, so `f` may be checked before `H`'s bounds are final; it records that it assumed them and is checked again when they change, so its `once` supply meets the inferred `q: linear` (R-Bound at `x`). (kills `handler_summary`'s `self.mute == 0` → `!=`)
//~ ERROR R-Bound @9
effect Q { once op q() -> Unit; }
effect P { once op a() -> Unit; }
handler Once for Q { once q() cont k { resume k(()) } }
handler H[c: Q](n: Int) for P shared { once a() cont k { c.q(); f(self.n -% 1); resume k(()) } }
fn f(n: Int) -> Unit { if n > 0 { with x = Once { with h = H[x](n) { h.a() } } } else { () } }
fn main() -> Unit { f(2) }
