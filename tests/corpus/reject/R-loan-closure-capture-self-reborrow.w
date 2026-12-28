// corpus.md §5.S.4 R-loan-closure-capture-self-reborrow ❌ R-Loan: `s.p = &(*s.w).x` before a closure that hands `s` through a second `&mut` to a writer (`take(&mut ss)`, `ss = &mut s`): the capture depends on itself in the body as `s` does outside, so the write ends the loan `s` holds (R-Loan clause 15, R-Escape clause 4; decisions 14890, 14893)
// Accepted at e14b091f4 (frozen-referent), refused since decision 14890. Since decision 14893 a node is self-dependent only where a store made it so, and the body sees the stores into its captures. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: &mut &mut S) -> Int { (*(**v).w).x = 5; *(**v).p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    let g = || -> Int { let ss = &mut s; take(&mut ss) };
    g()
}
