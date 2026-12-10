// corpus.md §5.S.2 R-loan-two-phase-repoint-second-operand ❌ R-Loan: `f2(0, m, { m = &mut c; 0 })`: the reserved `&mut` operand second, re-pointed by the third; the call writes `b` and ends `w`'s loan (R-Loan clause 16; decision 8080)
// A rule making only the first operand two-phase (Rust's receiver rule) leaves this open; activation by the reservation closes it. Unchecked, `f` writes `b` through the operand while `w` still reads it: frozen-referent.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
fn f2(n0: Int, m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let m = &mut b;
    let w = &*m;
    let r = f2(0, m, { m = &mut c; 0 });
    r +% *w
}
