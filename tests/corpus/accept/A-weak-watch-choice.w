// corpus.md §5.V A-weak-watch-choice ✅ docs/state-machines.md R-Watch: a choice counts as served while another watches, whose watch ends with a choice for whatever is queued: on no path is what a worker was chosen for left with nobody told and nobody watching
// A worker chosen for `x` leaves its nap with its own completion beside the end of another's watch. Value 1 is `x`, which that watch met just before, queued and nobody told (decision 16962).
//~ WEAK 1
//~ EVERY value 0
struct Table: destruct {
    x: Atomic[Int],
    watch: Atomic[Int],
    told: Atomic[Int],
}
fn waits(t: &Table) -> Bool { atomic_load(&t.x, SeqCst) == 1 }
// `x` is pushed as nobody watches, so its push chooses the first; the other sets `watch` after a look
// that left something, and gives up.
fn leave(t: &Table) -> Unit {
    atomic_store(&t.x, 1, SeqCst);
    fence(SeqCst);
    if atomic_load(&t.watch, SeqCst) == 1 { return } else { () };
    if waits(t) { atomic_store(&t.told, 1, SeqCst) } else { () }
}
fn watch(t: &Table) -> Unit {
    atomic_store(&t.watch, 1, SeqCst);
    let met = waits(t);
    atomic_store(&t.watch, 0, SeqCst);
    if waits(t) { atomic_store(&t.told, 1, SeqCst) } else { () }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let t = Table { x: atomic(0), watch: atomic(0), told: atomic(0) };
        par[th] i in 0..2 { if i == 0 { leave(&t) } else { watch(&t) } };
        if atomic_load(&t.told, SeqCst) == 1 { 0 } else { 1 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
