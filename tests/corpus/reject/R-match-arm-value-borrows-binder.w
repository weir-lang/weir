// corpus.md §5.T R-match-arm-value-borrows-binder ❌ R-Escape
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness

// An arm's value `&x` borrows the arm's own binder, which ends with the arm, so `q` would dangle.
enum E: forget { V(Int), W }
fn main() -> Int {
    let y = 0;
    let e = V(5);
    let q = match e { V(x) => &x, W => &y };
    *q
}
