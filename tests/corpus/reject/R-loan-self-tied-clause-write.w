// corpus.md §5.K.207 R-loan-self-tied-clause-write ❌ R-Loan: a clause of a handler over `&mut s` writes what `s` itself borrows
// What `s.p` borrows lies behind `s.w`, which the clause writes through, so holding `s` keeps no loan there (decision 16716). Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
effect G { tail op g() -> Unit; }
handler HW(mut s: &mut S) for G { tail g() { (*self.s.w).x = 5 } }
fn main() -> Int {
    let z = 0;
    let o = Pt { x: 41, y: 0 };
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    with h = HW(&mut s) { h.g() }; *s.p
}
