// corpus.md §5.K.155 R-loan-callee-keeps-beside-lent-type ❌ R-Loan: `t0` may have been given `&mut h.n`, so `**t = 5` lands in `u` and in `h`, and ends the loan of `u` that `h` keeps: a borrow points wherever its type and what it holds let it (R-Store clause 9; decision 16260)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { f: &Int, n: Int }
fn touch(q: &mut S, x: &mut &mut Int) -> Unit { (*q).f = &**x; }
fn main() -> Int {
    let z = 7; let u = 4; let t0 = &mut u; let t = &mut t0;
    let h = S { f: &z, n: 1 };
    touch(&mut h, t);
    **t = 5;
    *h.f
}
