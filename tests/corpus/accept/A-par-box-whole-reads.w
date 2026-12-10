// corpus.md §5.K.19 A-par-box-whole-reads ✅ R-par-box-whole-read-field-write's neighbour: both `par` branches copy the shared box's contents whole, `*x`, and two reads never race (value 2)
// Decision 2360 (kills `M::read`'s `!` deleted before `copied`, decision 2281): a whole read of a box's contents that copies it reads each field, and only a move out writes them, so the two copies are unordered reads of one location and every path ends in an outcome.
//~ OUTCOME value 2
//~ EVERY value 2
effect E { tail op run() -> Int; }
struct S: forget copy { a: Int, b: Int }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let x = new[al] S { a: 1, b: 2 };
        let out = atomic(0);
        par[th] i in 0..2 {
            let y = *x;
            fetch_add(&out, y.a, SeqCst);
            ()
        };
        destroy[fr] x;
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
