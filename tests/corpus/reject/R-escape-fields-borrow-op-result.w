// corpus.md §5.L.4 R-escape-fields-borrow-op-result ❌ R-Escape, R-Loan
// `g.get()` returns what `*self.r` borrows at the perform (`b.v`, through `e`); `e` is re-targeted before `b` dies, and `p` is read after. The op result depends on the instance node, whose origins were what the fields borrow now, not at the perform: the perform now joins that storage into them (decision 344, R-Escape clause 6). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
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
        let p = { let b = B { v: 1 }; e = Bp(&b.v); let p = g.get(); e = I(0); p };
        *p
    }
}
