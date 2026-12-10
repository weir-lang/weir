// corpus.md §5.S.2 A-loan-excl-self-referent-beside-state ✅ R-Loan a borrow of a field of `self` held across a write through what another field borrows: the state and what its fields borrow are apart
// Decision 1460: `self`'s place is its state; `*self.p` is `*self`'s storage. Value 3.
//~ OUTCOME value 3
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut p: &mut P, n: Int) for G {
    tail go() { let r = &self.n; (*self.p).x = 5; *r }
}
fn main() -> Int {
    let s = P { x: 1, y: 2 };
    with g = H(&mut s, 3) { g.go() }
}
