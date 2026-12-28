// corpus.md §5.S.4 R-loan-shared-holder-writer-call ❌ R-Loan: as R-loan-shared-holder-call-result-write, the referent written through the writer `getw(&mut s)` hands back out of the holder (R-Loan clauses 14, 15; decision 15420)
// Accepted at e1503919f (frozen-referent; backlog L60 item 1): the writer handed back carries the holder's origins whole, the stored result included, which held no loan of what it points to. The holder now keeps the shared loan, which handing `&mut s` to a writer ends. Rust refuses its twin (E0502). Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn get(x: &&mut Int) -> &Int { &**x }
fn getw(s: &mut S) -> &mut Int { (*s).w }
fn main() -> Int {
    let o = 41;
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = get(&s.w);
    let w = getw(&mut s);
    *w = 5;
    *s.p
}
