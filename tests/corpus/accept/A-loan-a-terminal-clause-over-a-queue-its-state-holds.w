// corpus.md §5.K.208 A-loan-a-terminal-clause-over-a-queue-its-state-holds ✅ `o00` lends nothing of the queue, `o01` reads its own parameter, and the finalizer drains the queue
// Found by breaking the self-hosted check: with a mutant of `Clo__12917_1.call` (excl.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
effect E0 { terminal op o00(p0: &mut Int, p1: Int) -> !; once op o01(p0: Int, p1: Int) -> Int; }
handler H1[df: Fatal](mut q: Queue[Int, once]) for E0 {
    terminal o00(p0: &mut Int, p1: Int) { df.fatal("t") }
    once o01(p0: Int, p1: Int) cont k { let x2 = &p0; cancel k; *x2 }
    finally { let k3 = pop(self.q); resume k3(1); drop_empty(self.q); }
}
fn main() -> Int { 0 }
