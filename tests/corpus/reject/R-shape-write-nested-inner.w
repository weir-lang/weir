// corpus.md §5.T R-shape-write-nested-inner ❌ R-Loan
// Replacing the inner enum of a nested `match` ends the inner payload borrow. The outer one, `i`, is the writer: the store lands inside `*i`, so `o` stays `Wrap` and `i` keeps its variant node (R-ShapeStable clause 9; until decision 651 it was ended too, R-Escape).
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum Inner: forget copy { Val(Int), Empty }
enum Outer: forget copy { Wrap(Inner), Nothing }
fn main() -> Int {
    let o = Wrap(Val(9));
    match &mut o {
        Wrap(i) => match &mut *i {
            Val(p) => { *i = Empty; *p },
            Empty => 0,
        },
        Nothing => 0,
    }
}
