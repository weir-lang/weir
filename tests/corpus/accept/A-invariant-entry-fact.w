// corpus.md §5.W.11 A-invariant-entry-fact ✅ R-Invariant × R-EntryFact: a writer's declared entry fact establishes the invariant its write must keep
// `widen` writes `s.hi = d` and declares `s.lo <= d`, which with the invariant's `lo <= hi` of the old value keeps `lo <= hi`; its callers check the entry fact.
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn widen(s: &mut Span, d: usize) -> Unit requires s.lo <= d { s.hi = d; }
fn main() -> usize { 0usize }
