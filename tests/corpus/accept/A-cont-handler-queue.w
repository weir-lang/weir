// corpus.md §5.H.3 A-cont-handler-queue ✅ the scheduler owns its queue, and the queue dies with the handler

// --- shared setup ---
effect Park { once op park() -> Unit; }
// --- case ---
// The scheduler owns its linear queue; `finally` drains it and consumes it with `drop_empty`.
//~ OUTCOME value ()
//~ TRACE parked, resumed
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { event("parked"); push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    let x = 5;
    with s = Scheduler(queue()) { let r = &x; s.park(); event("resumed"); let y = *r; () }
}
//| let x = 5;
//| with s = scheduler() { s.spawn_here(|| { let r = &x; park(); print(*r) }); }
