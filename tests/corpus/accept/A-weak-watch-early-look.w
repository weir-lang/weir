// corpus.md §5.V A-weak-watch-early-look ✅ docs/state-machines.md R-Watch: a watcher that looks before it stops watching, and not after, loses a wake (value 1): a push between the two reads `watch` 1 and tells nobody
// A-weak-watch-chain with the watcher's look after its store of 0 left out, the defect that table's order excludes: exploration has to find it, or the other case shows nothing (decision 16962).
//~ WEAK 1
//~ OUTCOMES value 0 | value 1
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
// The watcher's last look, before it stops watching.
fn watcher(t: &Table) -> Unit {
    let took = take(t);
    atomic_store(&t.watch, 0, SeqCst)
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
