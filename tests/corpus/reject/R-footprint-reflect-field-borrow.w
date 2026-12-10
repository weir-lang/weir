// corpus.md §5.K.34 R-footprint-reflect-field-borrow ❌ R-Loan: the payload borrow `match &e`, taken while `w.o` holds `&mut e`, ends that `&mut`, so `set(&mut w)` uses an ended loan whatever its footprint (decision 7187)
// Until decision 7187 `set`'s footprint `{n}` kept `p` and the program was accepted. R-Loan clause 14 now holds both ways. A-footprint-reflect-field-borrow keeps the R-Footprint and W-FieldLoop point, and its mutant, through `match &*w.o`.
//~ ERROR R-Loan @11
enum Opt: forget copy { Full(Int), Empty }
struct N: forget copy { a: Int, b: Int }
struct W: forget copy { o: &mut Opt, n: N }
fn set(w: &mut W) -> Unit { comptime for f in fields<N>() { let r = &mut w.n.[f]; () } }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, n: N { a: 0, b: 0 } };
    match &e { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
