// corpus.md §5.K.153 R-realloc-raw-interior ❌ R-Linear: `k` is never consumed; unchecked, `realloc_raw` of a live allocation's own length at slot 1 fires the `raw` monitor first
// (kills `src/interp/raw.rs:350:38: replace || with && in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:350:48: replace || with && in M<'a, 'p, 't>::raw_op`) R-resize-raw-interior's `realloc_raw` twin (decision 1420): only slot 0 of an allocation of `n` slots may be moved; under either mutant the slots move and the run ends in an outcome.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc]() -> Int {
    let k = K {};
    let p = alloc_raw<Int>[al](2usize);
    let q = unsafe { realloc_raw[al](ptr_offset(p, 1usize), 2usize, 4usize) };
    unsafe { free_raw[al](q, 4usize) };
    0
}
