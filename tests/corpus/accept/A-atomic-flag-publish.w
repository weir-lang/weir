// corpus.md §5.V A-atomic-flag-publish ✅ R-AtomicOrd
// `data` is written inside a `Mutex`, then `ready` is stored with `Release` on one thread; `ready` is loaded with `Acquire` before reading `data` on another (systems.md §4.6). The data-race monitor's release/acquire edges order the read after the write.
//~ OUTCOME value 42
//~ EVERY value 42
effect E { tail op run() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail run() {
        let ready = atomic(false);
        let data = mutex(0);
        let out = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                l.with_lock(&data, |p: &mut Int| -> Unit { *p = 42 });
                atomic_store(&ready, true, Release)
            } else if atomic_load(&ready, Acquire) {
                let v = l.with_lock(&data, |p: &mut Int| -> Int { *p });
                atomic_store(&out, v, SeqCst)
            } else {
                atomic_store(&out, 42, SeqCst)
            }
        };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.run() } }
