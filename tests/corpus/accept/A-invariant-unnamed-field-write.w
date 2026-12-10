// corpus.md §5.W.11 A-invariant-unnamed-field-write ✅ R-Invariant: a write to a field the invariant does not name needs no invariant check (`value 2`)
// kills src/check/facts.rs:1137:82 replace == with != (invariant_before_write's `names` test must match the written field against the invariant's names; inverted, the unnamed `on` is taken as a named one and its write is refused).
//~ OUTCOME value 2
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize, on: Bool }
fn main() -> usize {
    let s = Span { lo: 2usize, hi: 5usize, on: true };
    s.on = false;
    s.lo
}
