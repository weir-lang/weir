// corpus.md §5.T R-shape-write-via-borrowed-struct-other-field ❌ R-Loan: the payload borrow `match &e`, taken while `w.o` holds `&mut e`, ends that `&mut`, so `set(&mut w)` uses an ended loan whatever it writes (decision 7189)
// Until decision 7189 `set`'s write of `w.n` alone kept the payload borrow and the program was accepted. R-Loan clause 14 now holds both ways. A-shape-write-via-borrowed-struct-other-field keeps the point through `match &*w.o`.
//~ ERROR R-Loan @10
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt, n: Int }
fn set(w: &mut W) -> Unit { w.n = 1 }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, n: 0 };
    match &e { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
