// corpus.md §5.K.67 R-store-through-maybe-reassigned-param-swap ❌ R-Store: R-store-through-maybe-reassigned-param with the store by a callee swapping what two `&mut` arguments point to, one of them `&mut *p`
// Decision 3713. `swap` leaves `w`, a borrow of `x`, where `&mut *p` points, the referent on the path that kept it; the block end and the exit judged `y` alone. Inside Kernel W. Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
fn exchange(a: &mut &Int, b: &mut &Int) -> Unit { let t = *a; *a = *b; *b = t }
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    if coin() { p = &mut y; } else { () };
    { let w = &x; exchange(&mut *p, &mut w) };
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
