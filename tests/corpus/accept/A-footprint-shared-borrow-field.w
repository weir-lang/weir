// corpus.md §5.K.34 A-footprint-shared-borrow-field ✅ R-Footprint: a callee re-pointing a shared borrow of an enum keeps a payload borrow of another enum
// `set` writes `w.r`, a `&Opt` field: re-pointing a shared borrow changes no shape (no write reaches through it), so `set` changes no shape behind `w` and `p`, a payload borrow of `e` through `w.o`, survives the call. Value 4. R-footprint-shared-borrow-field borrows `e` directly instead (decision 7188).
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt, r: &Opt }
fn set(w: &mut W) -> Unit { w.r = w.r }
fn main() -> Int {
    let e = Full(4);
    let g = Empty;
    let w = W { o: &mut e, r: &g };
    match &*w.o { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
