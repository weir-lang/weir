// corpus.md §5.K.155 R-loan-callee-keeps-behind-mut ❌ R-Loan: as R-loan-callee-keeps-beside-lent-type, the callee keeping the borrow behind `h.f: &mut &Int`: a loan the callee took is gone through only the loans held where it was taken (decision 16261)
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget { f: &mut &Int, n: Int }
fn touch(q: &mut S, x: &mut &mut Int) -> Unit { *(*q).f = &**x; }
fn main() -> Int {
    let z = 7; let u = 4; let t0 = &mut u; let t = &mut t0; let i = &z;
    let h = S { f: &mut i, n: 1 };
    touch(&mut h, &mut *t);
    **t = 5;
    let e = &h.f;
    ***e
}
