// corpus.md §5.S.4 A-loan-holder-call-result-read-first ✅ R-Loan: a holder of the `&mut` a call borrowing its local hands back (`pick(&mut m)`), a shared borrow `w = &*t.m` read before a writer is handed the holder: a loan ended after its last use ends nothing anyone sees (R-Loan clause 15; decision 14891)
// Rust accepts its twin. The write through `fset` lands on what `pick`'s result points to, which `w` borrowed, after `w`'s last read.
struct S: forget { m: &mut Int }
fn pick(b: &mut &mut Int) -> &mut Int { *b }
fn fset(t: &mut S) -> Unit { *(*t).m = 5 }
fn g(m: &mut Int) -> Int {
    let u = pick(&mut m);
    let t = S { m: u };
    let w = &*t.m;
    let r = *w;
    fset(&mut t);
    r +% *t.m
}
fn main() -> Int {
    let n = 1;
    g(&mut n)
}
