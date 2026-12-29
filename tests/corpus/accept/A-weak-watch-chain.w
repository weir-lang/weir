// corpus.md §5.V A-weak-watch-chain ✅ docs/state-machines.md R-Watch: the scheduler's push that wakes nobody while a sleeper watches, two workers' at once beside the watcher's last look: on no path is a continuation left queued with nobody told and nobody watching
// Each worker pushes one continuation (`x`, `y`) and computes on; the watcher takes one or none and stops watching, then tells a sleeper of what it leaves, or watches again. `lost` runs the told sleepers one after another, each telling the next. Value 0 on every path at one weak-memory deviation: the `SeqCst` push before the load of `watch` meets the `SeqCst` store of 0 before the look (decision 16962).
//~ WEAK 1
//~ EVERY value 0
struct Table: destruct {
    x: Atomic[Int],
    y: Atomic[Int],
    sleepers: Atomic[Int],
    watch: Atomic[Int],
    told: Atomic[Int],
}
// A worker's push of the one continuation on its shard `q`: it computes on, and never takes it.
fn ready(t: &Table, q: &Atomic[Int]) -> Unit {
    atomic_store(q, 1, SeqCst);
    fence(SeqCst);
    if atomic_load(&t.sleepers, SeqCst) == 0 { return } else { () };
    if atomic_load(&t.watch, SeqCst) == 0 { atomic_store(&t.told, 1, SeqCst) } else { () }
}
fn take(t: &Table) -> Bool {
    if atomic_swap(&t.x, 0, SeqCst) == 1 { true } else { atomic_swap(&t.y, 0, SeqCst) == 1 }
}
fn spare(t: &Table) -> Bool {
    if atomic_load(&t.x, SeqCst) == 1 { true } else { atomic_load(&t.y, SeqCst) == 1 }
}
// The watcher's last look, and how it leaves: one that gave up looks again before it sleeps, and
// owes what it leaves then as well.
fn watcher(t: &Table) -> Unit {
    let took = take(t);
    atomic_store(&t.watch, 0, SeqCst);
    if took { () } else { took = take(t); };
    if spare(t) {
        if took { atomic_store(&t.told, 1, SeqCst) } else { atomic_store(&t.watch, 1, SeqCst) }
    } else { () }
}
// Whether what is queued once all three have gone is lost: a sleeper that was told takes one, and
// tells the next of what it leaves.
fn lost(t: &Table) -> Bool {
    let told = atomic_load(&t.told, SeqCst) == 1;
    for i in 0..2 {
        if told {
            let took = take(t);
            told = spare(t);
        } else { () }
    };
    if spare(t) { atomic_load(&t.watch, SeqCst) == 0 } else { false }
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let t = Table { x: atomic(0), y: atomic(0), sleepers: atomic(2), watch: atomic(1), told: atomic(0) };
        par[th] i in 0..3 {
            if i == 0 { ready(&t, &t.x) } else { if i == 1 { ready(&t, &t.y) } else { watcher(&t) } }
        };
        if lost(&t) { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
