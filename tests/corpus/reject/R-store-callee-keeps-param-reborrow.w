// corpus.md §5.K.155 R-store-callee-keeps-param-reborrow ❌ R-Loan: `touch` keeps `&**a` in `p.f`; the write `**t = 5` through the caller's `&mut &mut Int` ends the loan `p` holds: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget { f: &Int }
fn touch(p: &mut P, a: &mut &mut Int) -> Unit { (*p).f = &**a; }
fn main() -> Int {
    let z = 7; let u = 4; let u1 = &mut u; let t = &mut u1; let p = P { f: &z };
    touch(&mut p, t);
    **t = 5;
    *p.f
}
