// corpus.md §5.K.67 R-store-through-maybe-reassigned-param-alias ❌ R-Store: R-store-through-maybe-reassigned-param through a copy `q` of `p`, reassigned on one path only
// Decision 3713. `q` points at the referent `*p` or at `y`. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    let q = p; if coin() { q = &mut y; } else { () };
    { let m = replace(&mut *q, &x); destroy m };
    **q
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
