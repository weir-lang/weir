// corpus.md §5.W.11 R-invariant-unnamed-field-literal ❌ R-Invariant: a literal's invariant names only `lo` and `hi`, but its unnamed `tag` calls a function that writes through an `&mut`, so the facts here do not establish the invariant
// kills src/check/facts.rs:1334:24 replace guard with true (check_invariant_literal's `inert` covers every field; forced true, the named fields `lo` and `hi` are read as fragment values though `tag` is not).
//~ ERROR R-Invariant @10
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize, tag: usize }
fn tagof(x: &mut usize) -> usize { *x = 0usize; 1usize }
fn main() -> usize {
    let a = 2usize;
    let b = 5usize;
    let c = 0usize;
    let s = Span { lo: a, hi: b, tag: tagof(&mut c) };
    s.tag
}
