// corpus.md §5.K.16 R-with-extra-cap-unchecked ❌ W-Arity

// `with h = H[t](1)` supplies a capability to a handler that declares none, with the right field count; unchecked, the run is ill-formed at the `with` instead of ignoring the extra capability and ending in an outcome. (kills `src/interp.rs:2855:50: replace || with && in M<'a, 'p>::eval`)
//~ ERROR W-Arity @8
//~ UNCHECKED ill-formed
effect E { tail op get() -> Int; }
handler H(n: Int) for E { tail get() { self.n } }
fn main[t: Throw]() -> Int { with h = H[t](1) { h.get() } }
