// corpus.md §5.T A-shape-payload-store-through-binder ✅ R-ShapeStable: a store through a payload binder keeps the binder
// R-shape-write-nested-inner's neighbour: `*w = Empty` changes the inner enum's variant, but it lands inside `*w`, so `e` stays `A` and `w` keeps its variant node (R-ShapeStable clause 9); the match after the store reads `Empty`. Value 7.
//~ OUTCOME value 7
enum Opt: forget copy { Full(Int), Empty }
enum Outer: forget copy { A(Opt), B }
fn main() -> Int {
    let e = A(Full(3));
    match &mut e {
        A(w) => { *w = Empty; match &*w { Full(y) => *y, Empty => 7 } },
        B => 0,
    }
}
