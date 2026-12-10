// corpus.md §5.T R-match-arm-binder-held-escape ❌ R-Escape
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness

// `r`, declared outside the `match`, stores a borrow of the arm's binder `x`, which ends with the arm; reading `*r` after the `match` reads a dead binder.
enum E: forget { V(Int), W }
fn main() -> Int {
    let y = 0;
    let r = &y;
    let e = V(5);
    match e { V(x) => { r = &x }, W => () };
    *r
}
