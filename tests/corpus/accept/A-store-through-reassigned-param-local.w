// corpus.md §5.K.67 A-store-through-reassigned-param-local ✅ R-store-through-reassigned-param's neighbour: `p` is reassigned to borrow a local `y` first, so the store of `&x` through it lands in `y`, not in the caller's storage
// Decision 3663. Rejected before it: the exit walked from `p`'s origins, `y`. Value 5.
//~ OUTCOME value 5
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    p = &mut y;
    *p = &x;
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% (*r -% 1)
}
