// corpus.md §5.V A-weak-batch-choice ✅ docs/state-machines.md R-Cont: no batch moves while another thread sleeps, so what a sleeper was chosen for keeps its place until it is taken to run
// A thief would move `z` from shard `a` to its own `b`, behind what it runs; a worker chosen for `z` leaves its nap with its own, finds `z` in its place or not, and passes the choice to the third, which sleeps. Value 1 is `z` queued beside it with nobody told (decision 16961).
//~ WEAK 1
//~ EVERY value 0
struct Two: destruct {
    a: Atomic[Int],
    b: Atomic[Int],
    sleepers: Atomic[Int],
    told: Atomic[Int],
}
fn steal(s: &Two) -> Unit {
    if atomic_load(&s.sleepers, SeqCst) == 0 {
        atomic_store(&s.a, 0, SeqCst);
        atomic_store(&s.b, 1, SeqCst)
    } else { () }
}
fn leave(s: &Two) -> Unit {
    let was = fetch_sub(&s.sleepers, 1, SeqCst);
    if atomic_load(&s.a, SeqCst) == 0 { return } else { () };
    if atomic_load(&s.sleepers, SeqCst) == 0 { () } else { atomic_store(&s.told, 1, SeqCst) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Two { a: atomic(1), b: atomic(0), sleepers: atomic(2), told: atomic(0) };
        par[th] i in 0..2 { if i == 0 { steal(&s) } else { leave(&s) } };
        if atomic_load(&s.told, SeqCst) == 1 { 0 } else { 1 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
