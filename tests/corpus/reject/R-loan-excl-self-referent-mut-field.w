// corpus.md §5.K.184 R-loan-excl-self-referent-mut-field ❌ R-Loan: the boundary of A-loan-excl-self-referent-other-field, `q` declared `mut`
// Decision 1842: what a `mut` field borrows is not tracked across the code that may re-point it (a callee handed `&mut self.q` may store into it any borrow of what `*self` reaches, R-Store clause 6), so it is still `*self` at a path no loan knows, which the write through `p` meets. Sound here, as decision 1460's case was; static only (no monitor sees a freeze).
//~ ERROR R-Loan @7
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut p: &mut P, mut q: &P) for G {
    tail go() { let r = &(*self.q).x; (*self.p).x = 5; *r }
}
fn main() -> Int {
    let s = P { x: 1, y: 2 };
    let t = P { x: 3, y: 4 };
    with g = H(&mut s, &t) { g.go() }
}
