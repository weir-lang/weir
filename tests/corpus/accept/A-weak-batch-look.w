// corpus.md §5.V A-weak-batch-look ✅ docs/state-machines.md R-Cont: a batch moves while nobody else sleeps, so one that falls asleep finds it, on one shard or the other or on its way
// A thief would move `z` from shard `a` to its own `b`; a worker chosen for `z` leaves its nap with its own; a third counts itself, looks at both and sleeps where `off` is what `on` was before. Value 1 is `z` queued beside a sleeper that nobody told (decision 16961).
//~ WEAK 1
//~ EVERY value 0
struct Two: destruct {
    a: Atomic[Int],
    b: Atomic[Int],
    off: Atomic[Int],
    on: Atomic[Int],
    sleepers: Atomic[Int],
    told: Atomic[Int],
    asleep: Atomic[Int],
}
fn steal(s: &Two) -> Unit {
    let was = fetch_add(&s.off, 1, SeqCst);
    if atomic_load(&s.sleepers, SeqCst) == 0 {
        atomic_store(&s.a, 0, SeqCst);
        atomic_store(&s.b, 1, SeqCst)
    } else { () };
    let was = fetch_add(&s.on, 1, SeqCst);
    ()
}
fn leave(s: &Two) -> Unit {
    let was = fetch_sub(&s.sleepers, 1, SeqCst);
    if atomic_load(&s.a, SeqCst) == 0 { return } else { () };
    if atomic_load(&s.sleepers, SeqCst) == 0 { () } else { atomic_store(&s.told, 1, SeqCst) }
}
fn sleep(s: &Two) -> Unit {
    let was = fetch_add(&s.sleepers, 1, SeqCst);
    let on = atomic_load(&s.on, SeqCst);
    // `b` first: the look that a batch from `a` can go past.
    if atomic_load(&s.b, SeqCst) == 1 { return } else { () };
    if atomic_load(&s.a, SeqCst) == 1 { return } else { () };
    if atomic_load(&s.off, SeqCst) == on { atomic_store(&s.asleep, 1, SeqCst) } else { () }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Two { a: atomic(1), b: atomic(0), off: atomic(0), on: atomic(0), sleepers: atomic(1), told: atomic(0), asleep: atomic(0) };
        par[th] i in 0..3 { if i == 0 { steal(&s) } else { if i == 1 { leave(&s) } else { sleep(&s) } } };
        if atomic_load(&s.told, SeqCst) == 1 { 0 } else { atomic_load(&s.asleep, SeqCst) }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
