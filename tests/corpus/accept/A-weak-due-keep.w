// corpus.md §5.V A-weak-due-keep ✅ docs/state-machines.md R-Due: a worker goes on with a task beside a timer of its own, as the sleeper that looked for timers gives that up and reads who computes: on no path does the owner count on a look that nobody makes
// The sleeper takes back when it looks, then reads the owners, and says it again where one computes; the owner says that it computes, then reads whether anybody looks. Value 1 is a timer nobody looks for (decision 16964).
//~ WEAK 1
//~ EVERY value 0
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
    atomic_store(&t.keep, 0, SeqCst);
    if atomic_load(&t.computes, SeqCst) == 1 { atomic_store(&t.keep, 1, SeqCst) } else { () }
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
