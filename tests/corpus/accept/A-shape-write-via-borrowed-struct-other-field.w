// corpus.md §5.T A-shape-write-via-borrowed-struct-other-field ✅ R-shape-write-via-borrowed-struct-mut's neighbour: a callee writing a field beside the `&mut` keeps the payload borrow
// `set` writes `w.n` only, an `Int`: it changes no shape behind `w`, though `w.o` borrows `e`, so the payload borrow through `w.o` survives. R-shape-write-via-borrowed-struct-other-field borrows `e` directly instead (decision 7189).
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt, n: Int }
fn set(w: &mut W) -> Unit { w.n = 1 }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, n: 0 };
    match &*w.o { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
