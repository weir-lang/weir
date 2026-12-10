// corpus.md §5.W.3 R-ensures-returns-new-value ❌ R-EnsureFact: `grow` writes `v.len` and returns its new value; its `result <= v.len` speaks of `v.len` at entry (R-EnsureFact clause 2), which nothing bounds the new value by; run unchecked, `main`, which knew `v.len <= 4` before the call, indexes a 5-element array with 9
// The callee half of the entry-value reading: the caller keeps the atom over the value it handed (clause 3), so a return judged against the written term would let a stale bound through.
//~ ERROR R-EnsureFact @8
//~ UNCHECKED violation fact
struct V: forget copy { len: usize }
fn grow(v: &mut V) -> usize ensures result <= v.len {
    v.len = 9usize;
    v.len
}
fn main() -> u8 {
    let a = array_repeat(1u8, 5usize);
    let v = V { len: 4usize };
    if v.len <= 4usize { let r = grow(&mut v); array_get(&a, r) } else { 0u8 }
}
