// corpus.md §5.K.22 R-loan-shared-clause-handed-mut-s-edge-kernel ❌ R-Loan, R-SharedState: as R-sched-point-shared-clause-handed-mut-kernel at an S edge: the call suspends on a handler the clause installs, handed `&mut self.n`
// Decision 3603: the S edge of `g0[w]` is a scheduling point, and its `&mut self.n` argument is handed to it, so under the `shared` receiver it conflicts (`own_entry`, the S edge's causes). No child is pending (unchecked: value 1).
//~ ERROR R-Loan @9
//~ ERROR R-SharedState @9
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn g0[c: P](a0: &mut Int) -> Unit { c.pause() }
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump shared { tail bump() { with w = Now { g0[w](&mut self.n) }; 1 } }
fn main() -> Int { with c = H(1) { c.bump() } }
