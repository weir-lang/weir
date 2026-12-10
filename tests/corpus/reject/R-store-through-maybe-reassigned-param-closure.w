// corpus.md §5.K.67 R-store-through-maybe-reassigned-param-closure ❌ R-Store: R-store-through-maybe-reassigned-param with the store by a closure that captures `p`
// Decision 3713. The closure's call stores through its capture, whose place is `p`'s target. Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
fn put(q: &mut &Int, v: &Int) -> Unit { *q = v }
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    if coin() { p = &mut y; } else { () };
    { let c = |v: &Int| -> Unit { put(&mut *p, v) }; c(&x) };
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
