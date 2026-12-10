// corpus.md §5.D.2 R-par-index-mutex-escape ❌ R-Escape: a `par` branch stores a borrow of its index `i` into a `Mutex` declared outside the `par`, which is read after the branch ends
// Decision 3666 (hole, found by review during the R-Escape simplification attempt, decision 3660). The index's scope ends with its branch, but `check_par` ended it with `end_scope` alone and no scope-end escape check, so `m`'s payload kept a borrow of `i` and the read after the `par` dereferences a dead index. Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> Int; }
handler C[th: Threads, l: Lock] for E shared cross {
    tail get() {
        let z = 5;
        let m = mutex<&Int>(&z);
        par[th] i in 0..1 {
            l.with_lock(&m, |p: &mut &Int| -> Unit { *p = &i })
        };
        let n = l.with_lock(&m, |p: &mut &Int| -> Int { **p });
        n
    }
}
fn main[th: Threads, l: Lock]() -> Int { with c = C[th, l] { c.get() } }
