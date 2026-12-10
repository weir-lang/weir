// corpus.md §5.K.30 A-invariant-untouched-field-mut ✅ R-Invariant: `&mut` of a field no invariant names is allowed
// `tag` lies outside `lo <= hi`, so a `&mut` of it breaks nothing.
//~ OUTCOME value 7
struct Span: forget invariant lo <= hi { lo: usize, hi: usize, tag: usize }
fn bump(t: &mut usize) -> Unit { *t = 7usize; }
fn main() -> usize {
    let s = Span { lo: 1usize, hi: 2usize, tag: 0usize };
    bump(&mut s.tag);
    s.tag
}
