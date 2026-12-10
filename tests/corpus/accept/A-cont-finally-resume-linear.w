// corpus.md §5.L.5 A-cont-finally-resume-linear ✅ R-Conform

// The same `finally` (as R-cont-cancel-linear-popped) resuming the `linear` continuation. `finally` resumes a continuation a `linear` clause parked, as `linear` requires.
//~ OUTCOME value ()
//~ TRACE resumed
effect Park { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
struct L: linear { n: Int }
fn main() -> Unit { with s = Sched(queue()) { let l = L { n: 1 }; s.park(); event("resumed"); discard l } }
