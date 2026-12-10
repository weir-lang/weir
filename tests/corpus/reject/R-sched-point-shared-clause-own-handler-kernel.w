// corpus.md §5.K.22 R-sched-point-shared-clause-own-handler-kernel ❌ R-Loan, R-SharedState: a `shared` clause holds `&mut self.n` across a call whose callee installs a handler and suspends on it: a scheduling point with no S edge past the callee, where another task may enter the instance
// Decision 3600 (T4): `wait()`'s summary has `sched` (`Fixed`: it suspends on `Now`, which it installs) but no S edge, so in `bump`'s `shared` clause the call is a scheduling point (`point_check` → `own_entry`, `Entrant::Sched` under `Recv::Shared`, decision 2202) and `p` conflicts with it. Inside Kernel W since `KW.check`'s `pointCheck` reads `here.sched` in a `shared` clause (spikes/kw-sched-points/probes/shared-sched.w); A-shared-clause-mut-self-plain-call is the neighbour whose callee reaches no scheduling point. Nothing else enters the instance here, so no monitor fires (unchecked: value 2).
//~ ERROR R-Loan @9
//~ ERROR R-SharedState @9
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump shared { tail bump() { let p = &mut self.n; wait(); *p = *p +% 1; *p } }
fn main() -> Int { with c = H(1) { c.bump() } }
