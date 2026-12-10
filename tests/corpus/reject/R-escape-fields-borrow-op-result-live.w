// corpus.md §5.L.4 R-escape-fields-borrow-op-result-live ❌ R-Loan R-escape-fields-borrow-op-result with `p` read before `b` dies (decision 344)
// Rejected since decision 644: The body writes `e` while `g`'s field `r` borrows it: the instance holds the loan `&e` until the `with` ends (R-Loan, *Exclusivity*). Before: Default path: value 1.
//~ ERROR R-Loan @14
struct B: forget { v: Int }
enum E: forget copy { Bp(&Int), I(Int) }
effect X { tail op get() -> &Int; }
handler G(r: &E, z: &Int) for X shared {
    tail get() { match *self.r { Bp(p) => p, I(n) => self.z } }
}
fn main() -> Int {
    let e = I(0);
    let zero = 0;
    with g = G(&e, &zero) {
        let v = { let b = B { v: 1 }; e = Bp(&b.v); let p = g.get(); e = I(0); *p };
        v
    }
}
