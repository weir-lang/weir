// corpus.md §5.D.2 A-par-index-mutex-outer ✅ R-par-index-mutex-escape's neighbour: the branch stores a borrow of `z`, declared outside the `par`, and the read after it sees 5
// Decision 3666. Value 5.
//~ OUTCOME value 5
effect E { tail op get() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail get() {
        let z = 5;
        let m = mutex<&Int>(&z);
        par[th] i in 0..1 {
            l.with_lock(&m, |p: &mut &Int| -> Unit { *p = &z })
        };
        let n = l.with_lock(&m, |p: &mut &Int| -> Int { **p });
        n
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.get() } }
