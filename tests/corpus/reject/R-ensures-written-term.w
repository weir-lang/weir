// corpus.md §5.W.3 R-ensures-written-term ❌ R-EntryFact: `take` declares `result < v.len` and writes `v.len`; after the call its `ensures` speaks of `v.len`'s entry value only (R-EnsureFact clause 3), so `at(&v, r)` cannot meet `i < v.len`; run unchecked, `at` is entered with `3 < 0`
// The call fixes `v.len` in a ghost term before it runs; R-OverflowFact forgets what the call writes, which ends the tie between `v.len` and that ghost.
//~ ERROR R-EntryFact @16
//~ UNCHECKED violation fact
struct V: forget copy { len: usize }
fn take(v: &mut V) -> usize requires 0 < v.len ensures result < v.len {
    let r = sub_proved(v.len, 1usize);
    v.len = 0usize;
    r
}
fn at(v: &V, i: usize) -> usize requires i < v.len { i }
fn main() -> usize {
    let v = V { len: 4usize };
    if 0usize < v.len {
        let r = take(&mut v);
        at(&v, r)
    } else { 0usize }
}
