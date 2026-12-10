// corpus.md §5.K.5 R-finally-cleanup-abort ❌ R-Edge, R-OnAbort; Core W reports R-Bound

// A throw crosses `Sched`, so its `finally` runs as cleanup. The continuation it resumes may throw again, and `self.q` is still held. Core W reports R-Bound (decisions 125, 334): the clauses are checked once, inference narrows the bound that would remove the error (the resume envelope excludes a body that aborts past the `with`), and R-Bound is at the `with` whose body does not satisfy it; the R-OnAbort the recheck found in `finally` under that body was its consequence. An outer throw unwinds through `Sched`, so its `finally` runs as cleanup; resuming there may abort again, and the queue is still held.
//~ ERROR R-Bound @12
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("x") } else { () } }
fn main() -> Unit { with t = Catch { with s = Sched(queue()) { s.park(); go[t](1); () } } }
//| finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
