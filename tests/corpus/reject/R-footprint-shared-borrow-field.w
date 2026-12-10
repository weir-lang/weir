// corpus.md §5.K.34 R-footprint-shared-borrow-field ❌ R-Loan: the payload borrow `match &e`, taken while `w.o` holds `&mut e`, ends that `&mut`, so `set(&mut w)` uses an ended loan whatever its footprint (decision 7188)
// Until decision 7188 `set`'s footprint `{r}`, a re-pointed shared borrow, kept `p` and the program was accepted. R-Loan clause 14 now holds both ways. A-footprint-shared-borrow-field keeps the R-Footprint point through `match &*w.o`.
//~ ERROR R-Loan @11
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt, r: &Opt }
fn set(w: &mut W) -> Unit { w.r = w.r }
fn main() -> Int {
    let e = Full(4);
    let g = Empty;
    let w = W { o: &mut e, r: &g };
    match &e { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
