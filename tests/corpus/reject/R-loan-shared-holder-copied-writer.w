// corpus.md §5.S.4 R-loan-shared-holder-copied-writer ❌ R-Loan: as R-loan-shared-holder-call-result-write, the referent written through a writer copied out of the holder (`let w = s.w`) (R-Loan clauses 14, 15; decision 15420)
// Accepted at e1503919f (frozen-referent; backlog L60 item 1, L61 item 1 (b)): the writer carries the holder's origins whole (clause 28), the stored result included, which held no loan of what it points to. With the shared loan's `behind` kept by the holder, the write through `w` ends it. Rust refuses its twin at the copy (E0505). Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn get(x: &&mut Int) -> &Int { &**x }
fn main() -> Int {
    let o = 41;
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = get(&s.w);
    let w = s.w;
    *w = 5;
    *s.p
}
