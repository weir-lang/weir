// corpus.md §5.K.67 R-store-through-maybe-reassigned-param-call ❌ R-Store: R-store-through-maybe-reassigned-param with the store by a callee, `put(&mut *p, &x)`
// Decision 3713. The callee's write-back lands where the argument `&mut *p` points, the referent or `y`; it took the loan of `y` alone. Inside Kernel W. Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
fn put(q: &mut &Int, v: &Int) -> Unit { *q = v }
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    if coin() { p = &mut y; } else { () };
    put(&mut *p, &x);
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
