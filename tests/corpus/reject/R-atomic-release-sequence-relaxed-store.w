// corpus.md §5.V R-atomic-release-sequence-relaxed-store ❌ R-UnsafeScope: the writer publishes a slot with a `Release` store of 1, then stores 2 with `Relaxed`; the reader's `Acquire` load that sees 2 reads the slot by a `ptr_read` outside `unsafe` (decision 15371)
// `ptr_read` is `unsafe` code's (R-UnsafeScope). Unchecked: only RMWs continue a release sequence (C++20 [intro.races] p5), so the `Acquire` load that reads the `Relaxed` store of 2 acquires nothing of the `Release` store of 1 before it, and the read of the slot races with branch 0's write: the monitor reports `violation data-race`. A cell that kept one clock for every release made the load acquire the first store's and missed it.
//~ ERROR R-UnsafeScope @20
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](1usize);
        let src = atomic(n);
        let flag = atomic(0);
        let out = atomic(0);
        par[th] i in 0..2 {
            let p = atomic_load(&src, Relaxed);
            if i == 0 {
                unsafe { ptr_write(p, 7) };
                atomic_store(&flag, 1, Release);
                atomic_store(&flag, 2, Relaxed)
            } else {
                if atomic_load(&flag, Acquire) == 2 {
                    let o = fetch_add(&out, ptr_read(p), Relaxed);
                    ()
                } else {
                    ()
                }
            }
        };
        unsafe { free_raw[fr](n, 1usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
