// corpus.md §5.W.11 R-invariant-nested-complete ❌ R-Init: a nested field of uninitialised `w` is read, and the invariant of its `Span` still backs the `Wrap` invariant at completion
// kills src/check/facts.rs:1110:50 replace && with || (invariant_atoms skips a container only when both its root and path equal the completed base; with `||`, the nested `w.inner` container is wrongly skipped, so `w.k`'s invariant is not established at completion).
//~ ERROR R-Init @9
struct Span: forget copy invariant lo <= hi, hi <= 9usize { lo: usize, hi: usize }
struct Wrap: forget copy invariant k <= 9usize { inner: Span, k: usize }
fn build(s: Span) -> Wrap {
    let w: Wrap = uninit;
    w.inner = s;
    w.k = w.inner.lo;
    w
}
fn main() -> usize {
    let s = Span { lo: 1usize, hi: 4usize };
    let w = build(s);
    w.k
}
