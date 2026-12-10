// corpus.md §5.W.11 R-invariant-init-incomplete ❌ R-Invariant: a value initialised field by field into a state the invariant forbids
// The check runs when the last field is set.
//~ ERROR R-Invariant @8
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn main() -> usize {
    let s: Span = uninit;
    s.lo = 4usize;
    s.hi = 1usize;
    s.hi
}
