// corpus.md §5.K.17 R-bound-quiet-sched-instance-kernel ❌ R-Bound: a `quiet` capability parameter supplied an instance whose `tail` clause installs a handler and suspends on it, a scheduling point by itself
// Decision 3600 (T3): `HS`'s clause suspends on `Now`, which it installs, so `HS`'s signature has `sched` (`Precheck::sched`) and `h`'s declared `quiet` bound refuses it at `h[m]` (`CapBound::violations`). Inside Kernel W since `KW.check`'s `Bound.violations` reads `quiet` (spikes/kw-sched-points/probes/quiet-sched.w). No child is pending, so nothing meets the point (unchecked: value ()).
//~ ERROR R-Bound @9
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
effect Q { tail op go() -> Unit; }
handler HS for Q { tail go() { with w = Now { w.pause() } } }
pub fn h[c: Q quiet]() -> Unit { c.go() }
fn main() -> Unit { with m = HS { h[m]() } }
