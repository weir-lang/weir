// corpus.md §5.S.2 R-loan-two-phase-repoint-under-if ❌ R-Loan: `f(m, { if c == 2 { m = &mut c } else { m = &mut d }; 0 })`: a re-point on both arms of an `if` is a strong update of `m` on every path; the call writes `b` through its reservation and ends `w`'s loan (R-Loan clause 16; decision 8080)
// Unchecked, `f` writes `b` through the operand while `w` still reads it: frozen-referent.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let d = 3;
    let m = &mut b;
    let w = &*m;
    let r = f(m, { if c == 2 { m = &mut c } else { m = &mut d }; 0 });
    r +% *w
}
