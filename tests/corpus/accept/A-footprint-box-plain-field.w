// corpus.md §5.K.34 A-footprint-box-plain-field ✅ R-Footprint: a callee writing into a box of a struct with no enum keeps a payload borrow
// `set` writes `w.b.x`, an `Int` behind a box holding no shape, so it changes no shape behind `w` (its footprint is `{b.x}`, without `and its shape`) and `p`, a payload borrow through `w.o`, survives the call. Value 4. R-footprint-box-plain-field borrows `e` directly instead (decision 7185).
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct P: forget { x: Int }
struct W: forget { o: &mut Opt, b: Box[home] P }
fn set(w: &mut W) -> Unit { w.b.x = 1 }
fn main[al: Alloc]() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, b: new[al] P { x: 0 } };
    let n = match &*w.o { Full(p) => { set(&mut w); *p }, Empty => 0 };
    forget w;
    n
}
