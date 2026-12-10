// corpus.md §5.K.67 R-store-through-reassigned-param-copy ❌ R-Store: R-store-through-reassigned-param with the store through a reborrow `q` of `p`
// Decision 3663 (hole, found by review during the R-Escape simplification attempt, decision 3660). The store lands in the referent `*p` through `q`; `p = p2` then leaves nothing the old exit walk started from reaching it. Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &Int, p2: &mut &Int) -> Int {
    let x = 5;
    let q = &mut *p;
    *q = &x;
    p = p2;
    0
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    let r2 = &z;
    f(&mut r, &mut r2);
    *r
}
