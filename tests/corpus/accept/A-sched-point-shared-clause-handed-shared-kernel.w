// corpus.md §5.K.22 A-sched-point-shared-clause-handed-shared-kernel ✅ R-Loan: R-sched-point-shared-clause-handed-mut-kernel's neighbour handing `&self.n`: a shared borrow does not conflict with a `shared` receiver
// Decision 3603: the handed argument is no `&mut`, so it cannot write the state the caller's children may enter in shared mode (Mode, `Borrower::of`). Value 1. `H`'s `n` is declared without `mut`, which no clause writes: as a `mut` field it is a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062).
//~ OUTCOME value 1
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
fn g0(a0: &Int) -> Unit { wait() }
effect Bump { tail op bump() -> Int; }
handler H(n: Int) for Bump shared { tail bump() { g0(&self.n); 1 } }
fn main() -> Int { with c = H(1) { c.bump() } }
