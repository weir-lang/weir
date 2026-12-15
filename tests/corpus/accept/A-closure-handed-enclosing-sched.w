// corpus.md §5.K.64 A-closure-handed-enclosing-sched ✅ R-Loan: a closure with no capability parameters, handed on, holds an enclosing parameter's loan at a scheduling point
// The loan is on `ks`'s parameter, which its summary carries to `main`: handing the closure on is not R-Loan (decision 735's `param_loans` keeps only loans on the closure's own parameters). Value 1. (kills `replace < with <= | == | >` and `replace || with &&` in `ClosureSig::param_loans` on the scheduling-point loan) Formerly A-closure-handed-enclosing-sched-child, whose two deferred same-thread children are retired with the `Spawn` stack.
//~ OUTCOME value 1
effect E { tail op run() -> Unit; tail op ping() -> Unit; tail op peek() -> &Int; }
handler H(n: Int, mut b: Int) for E {
    tail run() { with io = LocalExecutor { io.readable() }; self.b = self.b +% 1 }
    tail ping() { self.b = self.b +% 1 }
    tail peek() { &self.n }
}
fn run(g: fn() -> Int) -> Int { g() }
fn ks[e: E, f: E]() -> Int { run(|| -> Int { let p = e.peek(); f.run(); *p }) }
fn main() -> Int {
    with h = H(1, 0) { with h2 = H(5, 0) { ks[h, h2]() } }
}
