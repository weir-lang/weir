// corpus.md §5.K.52 R-layout-new-align-three ❌ R-Linear: `k` is never consumed; unchecked, `layout_new(8, 3)` fires the `raw` monitor first: 3 is no power of two
// (kills `src/interp/raw.rs:362:45: replace || with && in M<'a, 'p, 't>::raw_op`) The size fits, so only the alignment check rejects it.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main() -> Int {
    let k = K {};
    let l = unsafe { layout_new(8usize, 3usize) };
    0
}
