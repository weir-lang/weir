// corpus.md §5.W.11 R-invariant-lift-circular ❌ R-Invariant: a write that breaks an invariant is not proved using that invariant of the written value
// The write `s.hi = 0` must not assume `lo <= hi` of the written value: that made `s.lo == s.hi` look like an entry fact `s.lo <= s.lo` when a private writer lifted what its write needed (mutation fuzzer, decision 433). Run unchecked, `width` underflows.
//~ ERROR R-Invariant @14
//~ UNCHECKED violation fact
struct Span: forget copy invariant lo <= hi {
    lo: usize,
    hi: usize,
}

fn width(s: &Span) -> usize { sub_proved(s.hi, s.lo) }

fn shrink(s: &mut Span) -> Unit {
    {
        s.hi = sub_proved(1usize, 1usize);
    }
}

fn main() -> usize {
    let s = Span { lo: 2usize, hi: 5usize };
    shrink(&mut s);
    width(&s)
}
