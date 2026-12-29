// corpus.md §5.V A-weak-pop-keep ✅ docs/state-machines.md R-Nap: a thread that looks beside an idle owner's pop takes what that leaves behind, for it reads the queue's length before `idle`, and `idle` again under the queue's lock
// The owner naps with two queued and takes the first, `idle` to 0 before the length to 1; the other looks, and steals under the lock. Value 1 is the second left behind what the owner runs, by a thread that goes to sleep (decision 16960).
//~ WEAK 1
//~ EVERY value 0
struct Shard: destruct {
    len: Atomic[Int],
    idle: Atomic[Int],
    lock: Atomic[Int],
    lost: Atomic[Int],
}
// Tried once: a path on which the lock is held is another's, which ends as this one would.
fn locked(s: &Shard) -> Bool { atomic_swap(&s.lock, 1, SeqCst) == 0 }
fn take_own(s: &Shard) -> Unit {
    if locked(s) {
        atomic_store(&s.idle, 0, SeqCst);
        let was = fetch_sub(&s.len, 1, SeqCst);
        atomic_store(&s.lock, 0, SeqCst)
    } else { () }
}
fn look(s: &Shard) -> Unit {
    let n = atomic_load(&s.len, SeqCst);
    let idle = atomic_load(&s.idle, SeqCst);
    if n > idle { () } else { atomic_store(&s.lost, 1, SeqCst); return };
    if locked(s) { () } else { return };
    let keep = atomic_load(&s.idle, SeqCst);
    if atomic_load(&s.len, SeqCst) > keep {
        let was = fetch_sub(&s.len, 1, SeqCst);
        ()
    } else { atomic_store(&s.lost, 1, SeqCst) };
    atomic_store(&s.lock, 0, SeqCst)
}
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = Shard { len: atomic(2), idle: atomic(1), lock: atomic(0), lost: atomic(0) };
        par[th] i in 0..2 { if i == 0 { take_own(&s) } else { look(&s) } };
        atomic_load(&s.lost, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
