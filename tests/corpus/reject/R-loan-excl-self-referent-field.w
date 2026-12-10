// corpus.md §5.S.2 R-loan-excl-self-referent-field ❌ R-Loan `let r = &(*self.p).x; (*self.p).x = 5; *r` in a clause, `p` a field borrowing the `with`'s `q`
// Decision 1460: what a field of `self` borrows had no place for loans (`*self.p` lent no storage), so the write ended no loan of it and `*r` read 5 where the freeze promises 1 (W-Type clause 15). Now `*self.p` is `*self`'s storage at a path no loan knows. Unchecked, `r` was made through the instance's state and no clause of it was entered before `*r`, so it freezes `x` from its making and frozen-referent sees the write (decision 7105; static only before).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct P: forget copy { x: Int, y: Int }
effect G { tail op go() -> Int; }
handler H(mut p: &mut P) for G {
    tail go() {
        let r = &(*self.p).x;
        (*self.p).x = 5;
        *r
    }
}
fn main() -> Int {
    let q = P { x: 1, y: 2 };
    with g = H(&mut q) { g.go() }
}
