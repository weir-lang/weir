// corpus.md §5.T A-shape-payload-nested-variant-set ✅ R-ShapeStable: a callee changing the variant of a payload keeps the borrow of that payload
// `clr` changes `*w`'s variant, but `w` points into `A`'s payload, so `e` stays `A` and `w` stays valid (R-ShapeStable clause 5); the match after the call reads `Empty`. Value 7.
//~ OUTCOME value 7
enum Opt: forget copy { Full(Int), Empty }
enum Outer: forget copy { A(Opt), B }
fn clr(o: &mut Opt) -> Unit { *o = Empty }
fn main() -> Int {
    let e = A(Full(3));
    match &mut e {
        A(w) => { clr(w); match &*w { Full(y) => *y, Empty => 7 } },
        B => 0,
    }
}
