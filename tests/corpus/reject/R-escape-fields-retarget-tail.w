// corpus.md §5.L.4 R-escape-fields-retarget-tail ❌ R-Loan
// Conservative, no monitor: `G`'s `tail` clause keeps nothing of what `*self.r` borrows past the perform, but the perform joins `b` into the instance's origins, so `g.x()` after `b` dies is rejected. The precision cost of decision 344: R-Escape does not ask the handler's summary whether its clauses keep what the fields borrow (an op result that borrows it, a suspending clause).
//~ ERROR R-Loan @14
struct B: forget { v: Int }
enum E: forget copy { Bp(&Int), I(Int) }
effect X { tail op x() -> Int; }
handler G(r: &E) for X shared {
    tail x() { match *self.r { Bp(p) => *p, I(n) => n } }
}
fn main() -> Int {
    let e = I(0);
    let q = &e;
    with g = G(q) {
        let z = { let b = B { v: 1 }; e = Bp(&b.v); let z = g.x(); e = I(0); z };
        z +% g.x()
    }
}
