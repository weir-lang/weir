// corpus.md §5.S.1 A-loop-own-queue ✅ A clause pushes `k` into a local `queue()` and pops and resumes from it in a `loop`

// the queue's owner stays the clause's across the back edge. Halt "pop from an empty queue". (kills `owners != head.owners` → `==` in `check_loop`) A clause's local queue holding its own continuation stays its own around a loop's back edge (R-ContCapture, Owners).
//~ OUTCOME halt "pop from an empty queue"
effect Park { once op park() -> Unit; }
handler Sched[al: Alloc] for Park {
    once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); loop { let j = pop(q); resume j(()) } }
}
fn main[al: Alloc]() -> Unit { with s = Sched[al] { s.park() } }
