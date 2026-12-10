// corpus.md §5.S.2 R-loan-two-phase-repoint-later-operand ❌ R-Loan: `f(m, { w = &*m; m = &mut c; 0 })`: the later operand stores a shared borrow of `b` through `m` into the outer `w`, then re-points `m`; the call writes `b` through its reservation and ends `w`'s loan (R-Loan clause 16; decision 8080)
// Base activated the reservation at `c`, `m`'s referent at the call, and accepted this. Unchecked, `f` writes `b` through the operand while `w` still reads it: frozen-referent.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let d = 3;
    let m = &mut b;
    let w = &d;
    let r = f(m, { w = &*m; m = &mut c; 0 });
    r +% *w
}
