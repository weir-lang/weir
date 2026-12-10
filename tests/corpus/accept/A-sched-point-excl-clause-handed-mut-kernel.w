// corpus.md §5.K.22 A-sched-point-excl-clause-handed-mut-kernel ✅ R-Loan: R-sched-point-shared-clause-handed-mut-kernel's neighbour with an exclusive receiver: the caller's children cannot enter the instance while its clause runs, so the handed `&mut self.n` lends nothing at the scheduling point
// Decision 3603: `own_entry`'s `(Entrant::Children, Recv::Excl)` returns before the borrowers are read. Value 1.
//~ OUTCOME value 1
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
fn g0(a0: &mut Int) -> Unit { wait() }
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump { tail bump() { g0(&mut self.n); 1 } }
fn main() -> Int { with c = H(1) { c.bump() } }
