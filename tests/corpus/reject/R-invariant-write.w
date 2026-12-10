// corpus.md §5.W.11 R-invariant-write ❌ R-Invariant: field writes and `&mut` of a field that may break the invariant
// `s.hi = 0` may put `hi` below `lo`; `&mut s.lo` would let any code do so. Neither `bad` nor the private `make`, whose literal needs `a <= 3`, declares the entry fact that would establish the invariant.
//~ ERROR R-Invariant @7
//~ ERROR R-Invariant @8
//~ ERROR R-Invariant @9
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn make(a: usize) -> Span { Span { lo: a, hi: 3usize } }
pub fn bad(s: &mut Span) -> Unit { s.hi = 0usize; }
fn grab(s: &mut Span) -> &mut usize { &mut s.lo }
fn main() -> usize { 0usize }
