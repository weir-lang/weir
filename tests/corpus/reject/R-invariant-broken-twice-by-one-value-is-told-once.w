// corpus.md §5.K.208 R-invariant-broken-twice-by-one-value-is-told-once ❌ R-Invariant: `s.hi = 1` leaves `lo <= hi` false; the same assignment again breaks nothing that held
// Found by breaking the self-hosted check: with a mutant of `Facts::entails` (fact.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Invariant @9
//~ UNCHECKED outcome
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn main() -> usize {
    let s: Span = uninit;
    s.lo = 4usize;
    s.hi = 1usize;
    s.hi = 1usize;
    0
}
