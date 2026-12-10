// corpus.md §5.S.2 R-loan-two-phase-repoint-perform ❌ R-Loan: `e.set(m, { m = &mut c; 0 })` on a handler whose clause writes through its `&mut` operand: a perform's operand is activated where its reservation points, `b` (R-Loan clause 16; decision 8080)
// Unchecked, the clause writes `b` while `w` reads it: frozen-referent.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
effect E { tail op set(m: &mut Int, n: Int) -> Int; }
handler HE for E { tail set(m: &mut Int, n: Int) { *m = 5; n } }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let m = &mut b;
    let w = &*m;
    let r = with e = HE() { e.set(m, { m = &mut c; 0 }) };
    r +% *w
}
