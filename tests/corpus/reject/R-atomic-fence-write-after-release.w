// corpus.md §5.V R-atomic-fence-write-after-release ❌ R-UnsafeScope: `A-atomic-fence-message-passing` with the writer's second slot written after its `fence(Release)`, that slot read by a `ptr_read` outside `unsafe` (decision 3898)
// `ptr_read` is `unsafe` code's (R-UnsafeScope). Unchecked, branch 0's `Relaxed` store of `ready` publishes what its release fence knew, which is its write of the first slot but not of the second, made after the fence: on the path where branch 1 sees `ready`, its acquire fence orders the first slot's read and not the second's, so the monitor reports `violation data-race` (the fence advances its strand's clock, so a write after it is not covered).
//~ ERROR R-UnsafeScope @25
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](2usize);
        let src = atomic(n);
        let ready = atomic(false);
        let out = atomic(0);
        par[th] i in 0..2 {
            let p = atomic_load(&src, Relaxed);
            let q = ptr_offset(p, 1usize);
            if i == 0 {
                unsafe { ptr_write(p, 1) };
                fence(Release);
                unsafe { ptr_write(q, 2) };
                atomic_store(&ready, true, Relaxed);
                ()
            } else {
                let a = atomic_load(&ready, Relaxed);
                fence(Acquire);
                let x = if a { unsafe { ptr_read(p) } } else { 1 };
                let y = if a { ptr_read(q) } else { 2 };
                let o = fetch_add(&out, x +% y, Relaxed);
                ()
            }
        };
        unsafe { free_raw[fr](n, 2usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
