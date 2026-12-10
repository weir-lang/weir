// corpus.md §5.W.11 A-invariant-span ✅ R-Invariant: a struct invariant discharges a subtraction in another function
// `width` knows `lo <= hi` of any `Span`: every literal establishes it and every field write keeps it, so `sub_proved(s.hi, s.lo)` needs no `Panic`.
//~ OUTCOME value 2
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn width(s: &Span) -> usize { sub_proved(s.hi, s.lo) }
fn shrink(s: &mut Span) -> Unit {
    if s.lo < s.hi { s.hi = sub_proved(s.hi, 1usize); } else { () }
}
fn main() -> usize {
    let s = Span { lo: 2usize, hi: 5usize };
    shrink(&mut s);
    width(&s)
}
