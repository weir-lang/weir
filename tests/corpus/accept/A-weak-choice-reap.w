// corpus.md §5.V A-weak-choice-reap ✅ docs/state-machines.md R-Choice: a reaper that lies down looks once at what was queued before, and keeps the choice made of it until it looks for work or reaps again
// A push queues `z` and reads who sleeps; the reaper counts itself, raises its bit, looks, and sleeps where nothing was queued and nobody chose it. What it leaves with is `owed`. Value 1 is `z` queued beside a reaper that sleeps on or owes nothing (decision 16960).
//~ WEAK 1
//~ EVERY value 0
struct Reap: destruct {
    z: Atomic[Int],
    sleepers: Atomic[Int],
    bit: Atomic[Int],
    choice: Atomic[Int],
    owed: Atomic[Int],
}
fn push_one(s: &Reap) -> Unit {
    atomic_store(&s.z, 1, SeqCst);
    fence(SeqCst);
    if atomic_load(&s.sleepers, SeqCst) == 0 { return } else { () };
    if atomic_swap(&s.bit, 0, SeqCst) == 0 { return } else { () };
    atomic_store(&s.choice, 1, SeqCst)
}
fn reap(s: &Reap) -> Unit {
    let was = fetch_add(&s.sleepers, 1, SeqCst);
    atomic_store(&s.bit, 1, SeqCst);
    if atomic_load(&s.z, SeqCst) == 1 {
        atomic_store(&s.choice, 1, SeqCst)
    } else { () }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Reap { z: atomic(0), sleepers: atomic(0), bit: atomic(0), choice: atomic(0), owed: atomic(0) };
        par[th] i in 0..2 { if i == 0 { push_one(&s) } else { reap(&s) } };
        // Its nap is over where it has a choice, which it leaves with.
        atomic_store(&s.owed, atomic_swap(&s.choice, 0, SeqCst), SeqCst);
        if atomic_load(&s.owed, SeqCst) == 1 { 0 } else { atomic_load(&s.z, SeqCst) }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
