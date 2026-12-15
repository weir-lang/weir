// corpus.md §5.S.4 A-loan-holder-call-result-other-mut ✅ R-Loan: a holder of a call's `&mut` result (`pick(&mut m)`) beside a shared borrow taken through another `&mut` (`&*q`), handed whole to a writer: the write never lands on what `q` points to, so the shared borrow stays usable (R-Loan clause 15; decision 14891)
// Rust accepts its twin, as it does round r12553's review/pr/q7.weir.
struct S: forget { a: &Int, m: &mut Int }
fn pick(b: &mut &mut Int) -> &mut Int { *b }
fn fset(t: &mut S) -> Unit { *(*t).m = 5 }
fn g(m: &mut Int, q: &mut Int) -> Int {
    let u = pick(&mut m);
    let t = S { a: &*q, m: u };
    fset(&mut t);
    fset(&mut t);
    *t.a +% *t.m
}
fn main() -> Int {
    let n = 1;
    let o = 6;
    g(&mut n, &mut o)
}
