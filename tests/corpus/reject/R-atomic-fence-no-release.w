// corpus.md §5.V R-atomic-fence-no-release ❌ R-UnsafeScope: `A-atomic-fence-message-passing` with the writer's `fence(Release)` replaced by a `compiler_fence`, the slot read by a `ptr_read` outside `unsafe` (decision 3898)
// `ptr_read` is `unsafe` code's (R-UnsafeScope). Unchecked, branch 1's acquire fence acquires what the `Relaxed` reads heard, but a `Relaxed` write releases only what a release fence before it did, and there is none (a `compiler_fence` makes no edge), so on the path where branch 1 sees `ready` its read of the slot races with branch 0's write: the monitor reports `violation data-race`.
//~ ERROR R-UnsafeScope @26
//~ UNCHECKED violation data-race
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
                compiler_fence(SeqCst);
                atomic_store(&ready, true, Relaxed);
                let c = compare_exchange(&count, 0, 1, Relaxed, Relaxed);
                ()
            } else {
                let a = atomic_load(&ready, Relaxed);
                let b = fetch_add(&count, 1, Relaxed) == 1;
                fence(Acquire);
                let x = if a { ptr_read(p) } else { 1 };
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
