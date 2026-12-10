// corpus.md §5.V A-atomic-fence-message-passing ✅ R-AtomicOrd: a release fence before `Relaxed` writes and an acquire fence after `Relaxed` reads order two raw slots between `par` branches, through a store, a load, a successful CAS and an RMW, explored with the race monitor silent on every path (decision 3898)
// Branch 0 writes both slots, `fence(Release)`, then publishes with a `Relaxed` store of `ready` and a `Relaxed` CAS of `count`; branch 1 reads `ready` with a `Relaxed` load and `count` with a `Relaxed` `fetch_add`, then `fence(Acquire)`, and reads a slot only when its flag was seen. The fences make every such read happen after the write (C++ [atomics.fences]): the CAS and the store release what the release fence did, and the acquire fence acquires what the load and the RMW read. Each slot contributes its value or the same constant, so every path gives 3; `R-atomic-fence-no-acquire` and `R-atomic-fence-no-release` show the race either fence alone leaves.
//~ OUTCOME value 3
//~ EVERY value 3
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](2usize);
        let src = atomic(n);
        let ready = atomic(false);
        let count = atomic(0);
        let out = atomic(0);
        par[th] i in 0..2 {
            let p = atomic_load(&src, Relaxed);
            let q = ptr_offset(p, 1usize);
            if i == 0 {
                unsafe { ptr_write(p, 1); ptr_write(q, 2) };
                fence(Release);
                atomic_store(&ready, true, Relaxed);
                let c = compare_exchange(&count, 0, 1, Relaxed, Relaxed);
                ()
            } else {
                let a = atomic_load(&ready, Relaxed);
                let b = fetch_add(&count, 1, Relaxed) == 1;
                fence(Acquire);
                let x = if a { unsafe { ptr_read(p) } } else { 1 };
                let y = if b { unsafe { ptr_read(q) } } else { 2 };
                let o = fetch_add(&out, x +% y, Relaxed);
                ()
            }
        };
        unsafe { free_raw[fr](n, 2usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
