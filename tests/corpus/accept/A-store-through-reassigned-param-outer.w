// corpus.md §5.K.67 A-store-through-reassigned-param-outer ✅ R-store-through-reassigned-param's neighbour: the function stores what `p2` points to through `p`, an outer borrow, then reassigns `p`
// Decision 3663. `*p` holds `&z`, which outlives the call. Value 1.
//~ OUTCOME value 1
fn f(p: &mut &Int, p2: &mut &Int) -> Int {
    let x = 5;
    *p = *p2;
    p = p2;
    x -% 5
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    let r2 = &z;
    f(&mut r, &mut r2);
    *r
}
