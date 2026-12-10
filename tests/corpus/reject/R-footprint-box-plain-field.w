// corpus.md §5.K.34 R-footprint-box-plain-field ❌ R-Loan: the payload borrow `match &e`, taken while `w.o` holds `&mut e`, ends that `&mut`, so `set(&mut w)` uses an ended loan whatever its footprint (decision 7185)
// Until decision 7185 `set`'s footprint `{b.x}` (no shape) kept `p` and the program was accepted. R-Loan clause 14 now holds both ways. A-footprint-box-plain-field keeps the R-Footprint point through `match &*w.o`.
//~ ERROR R-Loan @11
enum Opt: forget copy { Full(Int), Empty }
struct P: forget { x: Int }
struct W: forget { o: &mut Opt, b: Box[home] P }
fn set(w: &mut W) -> Unit { w.b.x = 1 }
fn main[al: Alloc]() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, b: new[al] P { x: 0 } };
    let n = match &e { Full(p) => { set(&mut w); *p }, Empty => 0 };
    forget w;
    n
}
