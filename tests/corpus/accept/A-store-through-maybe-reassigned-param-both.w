// corpus.md §5.K.67 A-store-through-maybe-reassigned-param-both ✅ R-store-through-maybe-reassigned-param's neighbour: `p` is reassigned to borrow a local on both paths, so the store through it lands in a local, not in the caller's storage
// Decision 3713. Every path reassigns `p`: the join holds no referent, and the write-back lands in `y` or `y2` (decision 3663's precision gain, kept). Value 5 + 1.
//~ OUTCOME value 6
fn f(p: &mut &Int) -> Int {
    let x = 5;
    let y = &x;
    let y2 = &x; if coin() { p = &mut y; } else { p = &mut y2; };
    { let m = replace(&mut *p, &x); destroy m };
    **p
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    f(&mut r) +% *r
}
