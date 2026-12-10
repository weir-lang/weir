// corpus.md §5.W.3 A-ensures-other-field-written ✅ R-EnsureFact: `take` writes `v.cap` through its `&mut` parameter and declares `result < v.len`; its footprint leaves `v.len`, so the atom still ties the result to the caller's `v.len` and `at(&v, r)` meets `i < v.len`
// The neighbour of R-ensures-written-term: the same call, writing a field the atom does not name.
//~ OUTCOME value 3
struct V: forget copy { len: usize, cap: usize }
fn take(v: &mut V) -> usize requires 0 < v.len ensures result < v.len {
    let r = sub_proved(v.len, 1usize);
    v.cap = 0usize;
    r
}
fn at(v: &V, i: usize) -> usize requires i < v.len { i }
fn main() -> usize {
    let v = V { len: 4usize, cap: 9usize };
    if 0usize < v.len {
        let r = take(&mut v);
        at(&v, r)
    } else { 0usize }
}
