// corpus.md §5.V R-raw-field-read-races-free ❌ R-UnsafeScope: `ptr_ref` outside `unsafe` lends a node another branch may free (a pointer crosses `par` in an atomic cell: `Ptr` is not portable); the free is ordered after the read only by a `Relaxed` flag (decision 2281)
// Branch 0 reads the node's field `a` through `ptr_ref` and raises a flag `Relaxed`; branch 1, seeing the flag, destroys and frees the node. `ptr_ref` is `unsafe` code's (R-UnsafeScope clause 2). Unchecked, `Relaxed` gives no happens-before edge, so the free races the field read: `free_raw` and `destroy_raw` write each field of the value a slot holds, which a read through `ptr_ref` reaches as a field, and the monitor reports `violation data-race` (before decision 2281 it compared the free with the slot alone, and every path ended in an outcome).
//~ ERROR R-UnsafeScope @17
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
struct N: forget { a: Int, b: Atomic[u64] }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let p = alloc_raw<N>[al](1usize);
        unsafe { ptr_write(p, N { a: 5, b: atomic<u64>(0u64) }) };
        let flag = atomic(0);
        let out = atomic(0);
        let cp = atomic(p);
        par[th] i in 0..2 {
            let q = atomic_load(&cp, Relaxed);
            if i == 0 {
                let r = ptr_ref(q);
                let x = (*r).a;
                fetch_add(&out, x, SeqCst);
                atomic_store(&flag, 1, Relaxed)
            } else {
                if atomic_load(&flag, SeqCst) == 1 {
                    unsafe { destroy_raw[fr](q); free_raw[fr](q, 1usize) };
                    fetch_add(&out, 100, SeqCst);
                    ()
                } else { () }
            }
        };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
