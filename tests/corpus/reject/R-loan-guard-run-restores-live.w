// corpus.md §5.K.59 R-loan-guard-run-restores-live ❌ R-HandOut, R-Bound: after an abort point inside a nested block of the guarded expression, a borrow used after that block is still live
// The guard runs at `g[t](n)` in its own scope; checking resumes with the liveness of the code after the inner block, where `*p` reads the state `e.bump()` enters while `p` borrows it (R-Loan through `e`'s bound). Unchecked, `*p` reads after `bump` entered `H`. (kills `delete ctx.live = live; [stmt.delete_assign]`)
//~ ERROR R-HandOut @7
//~ ERROR R-Bound @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn f[e: Rd, t: Throw](n: Int) -> Int {
    { let p = e.peek(); { g[t](n); e.bump(); }; *p } on_abort { () }
}
fn main[t: Throw]() -> Int { with h = H(1) { f[h, t](2) } }
