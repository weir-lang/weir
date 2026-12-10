// corpus.md §5.S.2 A-loan-excl-self-referent-read-first ✅ R-Loan R-loan-excl-self-referent-field's neighbour: the field's referent is read by value before the write, so no loan of it is live there
// Decision 1460. Value 6.
//~ OUTCOME value 6
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut p: &mut P) for G {
    tail go() {
        let v = (*self.p).x;
        (*self.p).x = 5;
        v +% (*self.p).x
    }
}
fn main() -> Int {
    let q = P { x: 1, y: 2 };
    with g = H(&mut q) { g.go() }
}
