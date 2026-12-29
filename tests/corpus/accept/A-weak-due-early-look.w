// corpus.md §5.V A-weak-due-early-look ✅ docs/state-machines.md R-Due: a sleeper that reads who computes before it takes back when it looks loses a timer (value 1): the owner between the two finds that somebody looks
// A-weak-due-keep with the sleeper's two steps the other way round, the defect that order excludes: exploration has to find it, or the other case shows nothing (decision 16964).
//~ WEAK 1
//~ OUTCOMES value 0 | value 1
struct Table: destruct {
    computes: Atomic[Int],
    keep: Atomic[Int],
    told: Atomic[Int],
}
// Goes on with a task beside its timer in flight, which `keep` says somebody looks for in time.
fn owner(t: &Table) -> Unit {
    atomic_store(&t.computes, 1, SeqCst);
    if atomic_load(&t.keep, SeqCst) == 0 { atomic_store(&t.told, 1, SeqCst) } else { () }
}
// Before it sleeps again.
fn sleeper(t: &Table) -> Unit {
    let computes = atomic_load(&t.computes, SeqCst) == 1;
    atomic_store(&t.keep, if computes { 1 } else { 0 }, SeqCst)
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let t = Table { computes: atomic(0), keep: atomic(1), told: atomic(0) };
        par[th] i in 0..2 { if i == 0 { owner(&t) } else { sleeper(&t) } };
        if atomic_load(&t.told, SeqCst) == 1 { 0 } else { if atomic_load(&t.keep, SeqCst) == 1 { 0 } else { 1 } }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
