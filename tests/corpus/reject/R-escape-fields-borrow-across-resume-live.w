// corpus.md §5.L.4 R-escape-fields-borrow-across-resume-live ❌ R-Loan R-escape-fields-borrow-across-resume with `b` outliving the `with` (decision 344)
// Rejected since decision 644: The body writes `e` while `g`'s field `r` borrows it: the instance holds the loan `&e` until the `with` ends (R-Loan, *Exclusivity*). Before: Default path: value 1.
//~ ERROR R-Loan @16
struct B: forget { v: Int }
enum E: forget copy { Bp(&Int), I(Int) }
effect X { once op x() -> Int; }
handler G[al: Alloc](r: &E) for X shared {
    once x() cont k { match *self.r { Bp(p) => { let v = resume k(0); *p +% v }, I(n) => resume k(n) } }
}
fn main[al: Alloc]() -> Int {
    let e = I(0);
    let q = &e;
    let b = B { v: 1 };
    with g = G[al](q) {
        e = Bp(&b.v);
        let z = g.x();
        e = I(0);
        z
    }
}
