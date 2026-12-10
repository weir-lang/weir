// corpus.md §5.K.67 R-store-through-reassigned-param ❌ R-Store: a function stores a borrow of its local through `&mut` parameter `p`, then reassigns `p` to another parameter
// Decision 3663 (hole, found by review during the R-Escape simplification attempt, decision 3660). `p = p2` replaces `p`'s origins, and the exit check walked from them, not from the referent `*p` the caller's `r` is, which still holds `&x`: `main` reads `*r` after `x` ended. Borrow-liveness monitor.
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &Int, p2: &mut &Int) -> Int {
    let x = 5;
    *p = &x;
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
