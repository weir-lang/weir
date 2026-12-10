// corpus.md §5.T R-shape-write-via-callee ❌ R-Loan
// A callee handed `&mut e` may change its variant: the payload borrow of `e` ends at the call (the native build read a stale `&Int`).
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum E: forget copy { Bp(&Int), I(Int) }
fn clear(q: &mut E) -> Unit { *q = I(123456789) }
fn main() -> Int {
    let x = 5;
    let e = Bp(&x);
    match &mut e {
        Bp(p) => { clear(&mut e); **p },
        I(n) => *n,
    }
}
