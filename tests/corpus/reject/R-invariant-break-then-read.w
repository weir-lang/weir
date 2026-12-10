// corpus.md §5.W.11 R-invariant-break-then-read ❌ R-Invariant: a write breaking the invariant, then a subtraction relying on it
// Run unchecked, `width` underflows: the `fact` monitor fires on the `sub_proved` the invariant discharged.
//~ ERROR R-Invariant @9
//~ UNCHECKED violation fact
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn width(s: &Span) -> usize { sub_proved(s.hi, s.lo) }
fn main() -> usize {
    let s = Span { lo: 2usize, hi: 5usize };
    s.lo = 9usize;
    width(&s)
}
