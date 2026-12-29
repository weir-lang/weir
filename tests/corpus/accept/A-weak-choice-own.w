// corpus.md §5.V A-weak-choice-own ✅ docs/state-machines.md R-Choice: a worker chosen while its own completion is queued takes its own and passes each choice on: at the loop's top, at the nap's end, or its giver takes it back
// `z1` and `z2` are queued on others' shards, a bit each in the choice; `told` is what further sleepers were chosen for. Value 1 is one that nobody was told of in turn (decision 16960).
//~ WEAK 1
//~ EVERY value 0
struct Nap: destruct {
    idle: Atomic[Int],
    bit: Atomic[Int],
    choice: Atomic[Int],
    told: Atomic[Int],
}
fn give(s: &Nap, z: Int) -> Unit {
    if atomic_swap(&s.bit, 0, SeqCst) == 0 { let was = fetch_add(&s.told, z, SeqCst); return } else { () };
    let was = fetch_add(&s.choice, z, SeqCst);
    if atomic_load(&s.idle, SeqCst) == 0 {
        let was = fetch_add(&s.told, atomic_swap(&s.choice, 0, SeqCst), SeqCst);
        ()
    } else { () }
}
fn leave(s: &Nap) -> Unit {
    let first = atomic_swap(&s.choice, 0, SeqCst);
    if first == 0 { () } else { atomic_store(&s.bit, 1, SeqCst) };
    atomic_store(&s.idle, 0, SeqCst);
    atomic_store(&s.bit, 0, SeqCst);
    let last = atomic_swap(&s.choice, 0, SeqCst);
    let was = fetch_add(&s.told, first +% last, SeqCst);
    ()
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Nap { idle: atomic(1), bit: atomic(1), choice: atomic(0), told: atomic(0) };
        par[th] i in 0..3 {
            if i == 0 { give(&s, 1) } else {
                if i == 1 { give(&s, 2) } else {
                    leave(&s);
                    // Another nap: a choice of the first may come this late.
                    atomic_store(&s.idle, 1, SeqCst);
                    atomic_store(&s.bit, 1, SeqCst);
                    leave(&s)
                }
            }
        };
        if atomic_load(&s.told, SeqCst) == 3 { 0 } else { 1 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
