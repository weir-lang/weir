// corpus.md §5.K.34 R-footprint-deep-path ❌ R-Loan: the payload borrow `match &e`, taken while `w.o` holds `&mut e`, ends that `&mut`, so `set(&mut w)` uses an ended loan whatever its footprint (decision 7186)
// Until decision 7186 `set`'s footprint at depth 8 (no shape) kept `p` and the program was accepted. R-Loan clause 14 now holds both ways. A-footprint-deep-path keeps the R-Footprint point, and its mutants, through `match &*w.o`.
//~ ERROR R-Loan @18
enum Opt: forget copy { Full(Int), Empty }
struct D8: forget copy { x: Int }
struct D7: forget copy { d: D8 }
struct D6: forget copy { d: D7 }
struct D5: forget copy { d: D6 }
struct D4: forget copy { d: D5 }
struct D3: forget copy { d: D4 }
struct D2: forget copy { d: D3 }
struct D1: forget copy { d: D2 }
struct W: forget copy { o: &mut Opt, d: D1 }
fn set(w: &mut W) -> Unit { w.d.d.d.d.d.d.d.d.x = 1 }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, d: D1 { d: D2 { d: D3 { d: D4 { d: D5 { d: D6 { d: D7 { d: D8 { x: 0 } } } } } } } } };
    match &e { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
