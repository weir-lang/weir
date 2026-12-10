// corpus.md §5.U R-exit-finally-resumed-body ❌ R-Bound
// The exit leaves a body that `finally` resumed: `drop_empty(self.q)` after the `resume` is skipped, so the scheduler's resume envelope has no A and the `with` is R-Bound. Unchecked, the empty queue dies unconsumed.
//~ ERROR R-Bound @10
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn f() -> Int { with s = Sched(queue()) { s.park(); return 42 }; 0 }
fn main() -> Int { f() }
