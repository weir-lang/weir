// corpus.md §5.K.22 A-sched-point-excl-clause-own-handler-kernel ✅ R-Loan: as R-sched-point-shared-clause-own-handler-kernel with an exclusive receiver: the caller's children cannot enter an instance whose exclusive clause runs, so a scheduling point with no outer S edge lends nothing
// Decision 3600 (T4): `wait()` is a scheduling point with no S edge; under an exclusive receiver only tasks at an outer S edge could enter `H` (`own_entry`'s `(Entrant::Children, Recv::Excl)` returns), so `p` may stay live across it. Value 2.
//~ OUTCOME value 2
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump { tail bump() { let p = &mut self.n; wait(); *p = *p +% 1; *p } }
fn main() -> Int { with c = H(1) { c.bump() } }
