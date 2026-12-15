// corpus.md §5.K.67 R-store-through-maybe-repointed-op-result ❌ R-HandOut, R-Escape: an op result borrowing the caller's `r` through the handler's field is re-pointed at a local on one path only, then `replace` stores a borrow of a body local through it
// Decision 3893 (hole, found by the R-Escape simplification attempt's hunt, decision 3892). After the join `q` holds what the field borrows (`r`, through the instance's state, with no loan of its own) and the loan of `y`; the write-back took that one loan's place, `y`, so the store missed `r`, which `main` reads after `x` ended. Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Escape @19
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &mut &Int; }
handler H(mut r: &mut &Int) for E {
    tail get() { &mut *self.r }
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    with h = H(&mut r) {
        let x = 5;
        let w = 7;
        let y = &w;
        let q = h.get();
        if coin() { q = &mut y; } else { () };
        { let m = replace(&mut *q, &x); destroy m };
        **q
    };
    *r
}
