// corpus.md §5.S.2 R-loan-two-phase-repoint-field-store ❌ R-Loan: `f(m, { sw.r = &*m; m = &mut c; 0 })`: the later operand stores a shared borrow of `b` into an outer struct's field, then re-points `m`; the call ends that loan and `*sw.r` uses it (R-Loan clause 16; decision 8080)
// Unchecked, `f` writes `b` while `sw.r` reads it: frozen-referent.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct WR: forget { r: &Int }
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let d = 3;
    let m = &mut b;
    let sw = WR { r: &d };
    let r = f(m, { sw.r = &*m; m = &mut c; 0 });
    r +% *sw.r
}
