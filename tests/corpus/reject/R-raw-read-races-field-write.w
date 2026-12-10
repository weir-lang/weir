// corpus.md §5.V R-raw-read-races-field-write ❌ R-UnsafeScope: outside `unsafe`, one `par` branch writes a field of a raw slot's value through `ptr_mut` while the other copies the slot out with `ptr_read` (decision 2281)
// Decision 2360 (kills `raw_op`'s `Some(&Value::Obj(o))` arm deleted from `ptr_read`'s held object, decision 2281). `ptr_mut` and `ptr_read` are `unsafe` code's (R-UnsafeScope clause 2). Unchecked, `ptr_read` reads each field of the value the slot holds in place, which a write through `ptr_mut` reaches as a field, so the two are one location and the monitor reports `violation data-race`; recording the slot alone, every path would end in an outcome.
//~ ERROR R-UnsafeScope @17
//~ ERROR R-UnsafeScope @20
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
struct S: forget copy { a: Int, b: Int }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let p = alloc_raw<S>[al](1usize);
        unsafe { ptr_write(p, S { a: 1, b: 2 }) };
        let out = atomic(0);
        let cp = atomic(p);
        par[th] i in 0..2 {
            let q = atomic_load(&cp, Relaxed);
            if i == 0 {
                let m = ptr_mut(q);
                (*m).a = 5
            } else {
                let y = ptr_read(q);
                fetch_add(&out, y.a, SeqCst);
                ()
            }
        };
        unsafe { free_raw[fr](p, 1usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
