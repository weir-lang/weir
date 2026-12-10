// corpus.md §5.V A-mutex-contention-retry ✅ R-LockEnvelope
// Two `par` branches each add to one `Mutex[Int]`. When one is preempted inside its `with_lock` callback, the other blocks on the held lock and, once it is released, runs its own callback: every schedule counts both increments (`MutexWait` re-evaluates the whole perform, not its last argument).
//~ OUTCOME value 2
//~ EVERY value 2
effect E { tail op run() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail run() {
        let m = mutex(0);
        par[th] i in 0..2 {
            l.with_lock(&m, |p: &mut Int| -> Unit { *p = *p +% 1 })
        };
        l.with_lock(&m, |p: &mut Int| -> Int { *p })
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.run() } }
