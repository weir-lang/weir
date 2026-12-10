// corpus.md §5.L.5 R-discard-queue ❌ R-Linear

// `finally` discards the queue that may hold a parked continuation (resume monitor). `discard` of a queue that may hold a continuation abandons it; only `drop_empty` consumes a queue.
//~ ERROR R-Linear @9
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let q = self.q; discard q }
}
fn main() -> Unit { with s = Sched(queue()) { s.park() } }
