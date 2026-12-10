// corpus.md §5.K.67 R-store-through-maybe-reassigned-param ❌ R-Store: a function reassigns `&mut` parameter `p` to borrow a local on one path only, then `replace` stores a borrow of its local through `p`
// Decision 3713 (hole, found by `just deep`'s fresh-seed mutation run, seed 1810421380, mutant 54367 of A-store-through-reassigned-param-local). After the join `p` holds the referent `*p` and the loan of `y`; the write-back took the loan's place, `y`, for where `p` points, so the store missed the referent, which on the path that kept it is `main`'s `r`: `main` reads `*r` after `x` ended. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    if coin() { p = &mut y; } else { () };
    { let m = replace(&mut *p, &x); destroy m };
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
