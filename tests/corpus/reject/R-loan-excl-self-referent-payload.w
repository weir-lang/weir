// corpus.md §5.S.2 R-loan-excl-self-referent-payload ❌ R-Loan a payload binder of `*self.p` read after `*self.p = Empty`, `p` a field borrowing the `with`'s `q`
// Decision 1460: the write ends the binder's loan of `*self.p`, a place now (R-Escape on the retired variant until then, the shape monitor's).
//~ ERROR R-Loan @8
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect G { tail op go() -> Int; }
handler H(mut p: &mut Opt) for G {
    tail go() { match &*self.p { Full(v) => { *self.p = Empty; *v }, Empty => 0 } }
}
fn main() -> Int {
    let q = Full(4);
    with g = H(&mut q) { g.go() }
}
