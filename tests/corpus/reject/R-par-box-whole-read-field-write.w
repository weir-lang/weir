// corpus.md §5.K.19 R-par-box-whole-read-field-write ❌ R-Par: one `par` branch writes the field `(*x).a` of a shared box while the other copies its contents whole, `*x` (decision 2281)
// Unchecked, data-race monitor: a read of a box's contents whole reads each of its fields, so it and the field write are one location. Before decision 2281 the whole read recorded no access, and every path ended in an outcome.
//~ ERROR R-Par @13
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
struct S: forget copy { a: Int, b: Int }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let x = new[al] S { a: 1, b: 2 };
        let out = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                (*x).a = 5
            } else {
                let y = *x;
                fetch_add(&out, y.a, SeqCst);
                ()
            }
        };
        destroy[fr] x;
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
