// corpus.md §5.K.5 R-finally-unwind-cont ❌ R-Edge; Core W reports R-Bound

// `finally` aborts through `t` while the parked continuation is still in `self.q` (resume monitor). Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. `finally` aborts while the parked continuation is still in `self.q`; the continuation would be abandoned.
//~ ERROR R-Bound @12
//~ UNCHECKED violation resume
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park() -> Unit; }
handler Sched[t: Throw](mut q: Queue[Unit, once]) for Park {
    once park() cont k { event("parked"); push(self.q, k) }
    finally { t.throw("late"); let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit { with t = Catch { with s = Sched[t](queue()) { s.park(); event("resumed") } } }
//| finally { t.throw("late"); let k = pop(self.q); resume k(()); drop_empty(self.q) }
