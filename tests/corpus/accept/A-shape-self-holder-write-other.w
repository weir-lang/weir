// corpus.md §5.T A-shape-self-holder-write-other ✅ R-shape-write-via-callee-self-holder's neighbour
// The second call clears another enum: `e`'s payload borrow stays live (decision 316).
//~ OUTCOME value 5
enum E: forget copy { Bp(&Int), I(Int) }
fn clear(q: &mut E) -> Unit { *q = I(0) }
fn main() -> Int {
    let x = 5;
    let e = Bp(&x);
    let o = I(1);
    if false { clear(&mut e) } else { () };
    match &e {
        Bp(p) => {
            clear(&mut o);
            **p
        },
        I(n) => *n,
    }
}
