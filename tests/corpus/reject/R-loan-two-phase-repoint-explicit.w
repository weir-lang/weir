// corpus.md §5.S.2 R-loan-two-phase-repoint-explicit ❌ R-Loan: `f(&mut *m, { m = &mut c; 0 })`: an explicit reborrow operand, its place `*m` re-resolved at the call before the fix; activated where its loan points, `b` (R-Loan clause 16; decision 8080)
// `operand_target`'s `&mut p` branch re-read `loan_place(*m)` at the call and found `c`. Unchecked, `f` writes `b` through the operand while `w` still reads it: frozen-referent.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let m = &mut b;
    let w = &*m;
    let r = f(&mut *m, { m = &mut c; 0 });
    r +% *w
}
