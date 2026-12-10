// corpus.md §5.T R-shape-write-via-callee-self-holder ❌ R-Loan
// As R-shape-write-via-callee after an earlier `clear(&mut e)` on one path, which may have stored a borrow of `e` into `e`: `e` reaches itself, and the second call still writes it (decision 316).
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
enum E: forget copy { Bp(&Int), I(Int) }
fn clear(q: &mut E) -> Unit { *q = I(0) }
fn main() -> Int {
    let x = 5;
    let e = Bp(&x);
    if false { clear(&mut e) } else { () };
    match &e {
        Bp(p) => {
            clear(&mut e);
            **p
        },
        I(n) => *n,
    }
}
