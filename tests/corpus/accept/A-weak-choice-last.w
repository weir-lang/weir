// corpus.md §5.V A-weak-choice-last ✅ docs/state-machines.md R-Choice: of two workers chosen for one shard the last to spend its choice passes it on where something is queued there yet, and the first leaves that to it
// Two workers were chosen for a busy worker's shard. One leaves with its own completion, the other with what is queued there, as a second is queued and a third worker chosen for it, which leaves with its own. Value 1 is one left queued with nobody told once all have gone (decision 16960).
//~ WEAK 1
//~ EVERY value 0
struct Shard: destruct {
    queued: Atomic[Int],
    holders: Atomic[Int],
    told: Atomic[Int],
}
fn spend(s: &Shard) -> Unit {
    let had = fetch_sub(&s.holders, 1, SeqCst);
    if had > 1 { return } else { () };
    if atomic_load(&s.queued, SeqCst) == 0 { () } else { atomic_store(&s.told, 1, SeqCst) }
}
// The push, and its worker, which leaves with its own as well: here before it is counted, for the push
// chooses first and counts then.
fn push_one(s: &Shard) -> Unit {
    let was = fetch_add(&s.queued, 1, SeqCst);
    fence(SeqCst);
    spend(s);
    let was = fetch_add(&s.holders, 1, SeqCst);
    ()
}
fn take_one(s: &Shard) -> Unit {
    let was = fetch_sub(&s.queued, 1, SeqCst);
    spend(s)
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Shard { queued: atomic(1), holders: atomic(2), told: atomic(0) };
        par[th] i in 0..3 {
            if i == 0 { spend(&s) } else { if i == 1 { take_one(&s) } else { push_one(&s) } }
        };
        // One is left, whoever took the other.
        if atomic_load(&s.told, SeqCst) == 1 { 0 } else { 1 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
