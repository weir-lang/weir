// corpus.md §5.V A-weak-choice-own ✅ docs/state-machines.md R-Choice: where a worker's nap is and what it was chosen for are one word, which another changes from open alone: a worker that leaves its nap with its own completion passes on what it was chosen for, and one that sleeps can be chosen
// Two pushes, `z1` and `z2`, choose the worker or nobody, as it ends one nap, lies down to the next, looks and sleeps. The word is 0 awake, 4 open, else the choice. Value 1 is a push beside a worker that sleeps unwoken, with nobody told (decision 16960).
//~ WEAK 1
//~ EVERY value 0
struct Nap: destruct {
    word: Atomic[Int],
    bit: Atomic[Int],
    z1: Atomic[Int],
    z2: Atomic[Int],
    told: Atomic[Int],
    kernel: Atomic[Int],
    asleep: Atomic[Int],
    woken: Atomic[Int],
}
fn give(s: &Nap, z: &Atomic[Int], choice: Int) -> Unit {
    atomic_store(z, 1, SeqCst);
    fence(SeqCst);
    if atomic_load(&s.bit, SeqCst) == 0 { return } else { () };
    // Nobody to choose: each that sleeps later looks first, and one that was chosen looks yet.
    match compare_exchange(&s.word, 4, choice, SeqCst, SeqCst) {
        Ok(had) => { if atomic_load(&s.kernel, SeqCst) == 1 { atomic_store(&s.woken, 1, SeqCst) } else { () } },
        Err(now) => (),
    }
}
fn nap(s: &Nap) -> Unit {
    let first = atomic_swap(&s.word, 0, SeqCst);
    atomic_store(&s.bit, 0, SeqCst);
    if first == 4 { () } else { atomic_store(&s.told, first, SeqCst) };
    atomic_store(&s.word, 4, SeqCst);
    atomic_store(&s.bit, 1, SeqCst);
    if atomic_load(&s.z1, SeqCst) == 1 { return } else { () };
    if atomic_load(&s.z2, SeqCst) == 1 { return } else { () };
    atomic_store(&s.kernel, 1, SeqCst);
    if atomic_load(&s.word, SeqCst) == 4 { atomic_store(&s.asleep, 1, SeqCst) } else { () }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Nap { word: atomic(4), bit: atomic(1), z1: atomic(0), z2: atomic(0), told: atomic(0), kernel: atomic(0), asleep: atomic(0), woken: atomic(0) };
        par[th] i in 0..3 { if i == 0 { give(&s, &s.z1, 1) } else { if i == 1 { give(&s, &s.z2, 2) } else { nap(&s) } } };
        if atomic_load(&s.asleep, SeqCst) == 0 { return 0 } else { () };
        if atomic_load(&s.woken, SeqCst) == 1 { return 0 } else { () };
        1
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
