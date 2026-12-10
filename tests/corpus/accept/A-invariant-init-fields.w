// corpus.md §5.W.11 A-invariant-init-fields ✅ R-Invariant: per-field initialisation completes a struct whose invariant both paths establish
// Each branch sets `lo` and `hi` in order; the invariant is checked once the value is complete.
//~ OUTCOME value 4
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn width(s: &Span) -> usize { sub_proved(s.hi, s.lo) }
fn mk(a: usize, b: usize) -> Span {
    let s: Span = uninit;
    if a <= b { s.lo = a; s.hi = b; } else { s.lo = b; s.hi = a; };
    s
}
fn main() -> usize { let s = mk(7usize, 3usize); width(&s) }
