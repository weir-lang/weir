// corpus.md §5.V R-raw-copy-races-field-read ❌ R-UnsafeScope: outside `unsafe`, one `par` branch copies two slots with `ptr_copy` and raises a `Relaxed` flag; the other, seeing it, reads a field of the second slot's new value through `ptr_ref` (decision 2281)
// Decision 2360 (kills `raw_op`'s `dk + k` mutated to `dk * k` in `ptr_copy`, decision 2281). `ptr_copy` and `ptr_ref` are `unsafe` code's (R-UnsafeScope clause 2). Unchecked, `ptr_copy` writes each field of every value it copies, slot `dk + k` for the `k`-th, and `Relaxed` orders nothing, so the field read of slot 1 races with that write (`violation data-race`); recorded at slot `dk * k` = 0 instead, every path would end in an outcome.
//~ ERROR R-UnsafeScope @20
//~ ERROR R-UnsafeScope @24
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
struct S: forget copy { a: Int, b: Int }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let s = alloc_raw<S>[al](2usize);
        let d = alloc_raw<S>[al](2usize);
        unsafe { ptr_write(s, S { a: 1, b: 2 }); ptr_write(ptr_offset(s, 1usize), S { a: 3, b: 4 }) };
        let out = atomic(0);
        let flag = atomic(0);
        let cs = atomic(s);
        let cd = atomic(d);
        par[th] i in 0..2 {
            let q = atomic_load(&cd, Relaxed);
            if i == 0 {
                ptr_copy(atomic_load(&cs, Relaxed), q, 2usize);
                atomic_store(&flag, 1, Relaxed)
            } else {
                if atomic_load(&flag, SeqCst) == 1 {
                    let r = ptr_ref(ptr_offset(q, 1usize));
                    fetch_add(&out, (*r).a, SeqCst);
                    ()
                } else { () }
            }
        };
        unsafe { free_raw[fr](s, 2usize); free_raw[fr](d, 2usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
