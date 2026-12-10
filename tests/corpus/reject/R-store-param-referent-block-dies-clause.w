// corpus.md §5.O.2 R-store-param-referent-block-dies-clause ❌ R-Store: R-store-param-referent-block-dies in a `tail` clause, through its `&mut` op parameter
// Decision 3664 (hole, found by review during the R-Escape simplification attempt, decision 3660). The clause's referent `*p`, the perform site's storage, keeps the borrow of `x` past `x`'s block; the clause exit check (`clause_escape` → `stored_through`) never sees the path that halts. Borrow-liveness monitor.
//~ ERROR R-Store @12
//~ UNCHECKED violation borrow-liveness
effect E { tail op put(p: &mut &Int, c: Bool) -> Int; }
handler H[pr: Process] for E {
    tail put(p: &mut &Int, c: Bool) {
        if c {
            {
                let x = 5;
                let q = &mut *p;
                *q = &x;
            };
            let v = **p;
            pr.abort()
        } else {
            0
        }
    }
}
fn main[pr: Process]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[pr] { h.put(&mut r, coin()) }
}
