// corpus.md §5.W.11 R-invariant-literal-pub ❌ R-Invariant: a `pub` literal that does not establish the invariant
// A `pub` function declares its entry facts, so `lo: a` with nothing known of `a` fails.
//~ ERROR R-Invariant @5
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
pub fn make(a: usize) -> Span { Span { lo: a, hi: 3usize } }
fn main() -> usize { 0usize }
