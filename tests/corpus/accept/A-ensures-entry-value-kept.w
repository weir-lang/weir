// corpus.md §5.W.3 A-ensures-entry-value-kept ✅ R-EnsureFact: `grow` returns `v.len`'s entry value and then writes it; the caller fixed `v.len` in a ghost before the call (clause 3), so after it `result <= v.len` still bounds the result by 4 and indexes a 5-element array, though `v.len` is now 9
// The neighbour of R-ensures-returns-new-value and R-ensures-written-term: the write forgets `v.len`, not the ghost of the value the call was handed.
//~ OUTCOME value 1
struct V: forget copy { len: usize }
fn grow(v: &mut V) -> usize ensures result <= v.len {
    let r = v.len;
    v.len = 9usize;
    r
}
fn main() -> u8 {
    let a = array_repeat(1u8, 5usize);
    let v = V { len: 4usize };
    if v.len <= 4usize { let r = grow(&mut v); array_get(&a, r) } else { 0u8 }
}
