// corpus.md §5.K.67 R-store-through-maybe-reassigned-param-loop ❌ R-Store: R-store-through-maybe-reassigned-param with the reassignment in a loop
// Decision 3713. The loop's fixpoint joins the paths that reassigned `p` with the one that never did. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    let i = 0; loop { if i < 2 { if coin() { p = &mut y; } else { () }; i = i +% 1; } else { break } };
    { let m = replace(&mut *p, &x); destroy m };
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
