// corpus.md §5.S.4 R-loan-holder-reborrow-mut-mut-holder ❌ R-Loan: a holder of an `&mut` and a reborrow of it (`t.a = &*t.m`) handed through a second `&mut` (`fset2(&mut tt)`, `tt = &mut t`): the callee writes through the `&mut` the holder holds, so the loan the holder holds ends as when `t` itself is handed (R-Loan clause 15, R-Escape clause 4; decisions 13430, 14890)
// Accepted at e14b091f4 (frozen-referent): decision 13430 ended the loans of a local depending on itself only where the operand points at it, not where it lies behind an `&mut` the operand's target holds. The same holds for a wrapper `Wr { t: &mut t }` handed by `&mut`. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn fset2(x: &mut &mut S) -> Unit { *(**x).m = 5 }
fn g(m: &mut Int) -> Int {
    let k = 1;
    let t = S { a: &k, m: m };
    let w = &*t.m;
    t.a = w;
    let tt = &mut t;
    fset2(&mut tt);
    *t.a
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
