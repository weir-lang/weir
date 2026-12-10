// corpus.md §5.S.2 A-loan-excl-self-referent-other-field ✅ R-Loan `let r = &(*self.q).x; (*self.p).x = 5; *r`, `p` and `q` fields borrowing distinct locals, `q` a shared borrow not declared `mut`
// Decision 1842: `q` is never re-pointed (not `mut`, R-SharedState) and borrows shared, so what it borrows is its constructor argument's referent, frozen while the instance lives (W-Type clause 15); no write reaches it, so the write through `p` ends no loan of it. Was R-Loan @7 (decision 1460's one place for every field's referent). Value 3.
//~ OUTCOME value 3
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut p: &mut P, q: &P) for G {
    tail go() { let r = &(*self.q).x; (*self.p).x = 5; *r }
}
fn main() -> Int {
    let s = P { x: 1, y: 2 };
    let t = P { x: 3, y: 4 };
    with g = H(&mut s, &t) { g.go() }
}
