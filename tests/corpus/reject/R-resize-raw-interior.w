// corpus.md §5.K.52 R-resize-raw-interior ❌ R-Linear: `k` is never consumed; unchecked, `resize_raw` of a live allocation's own length at slot 1 fires the `raw` monitor first
// (kills `src/interp/raw.rs:281:38: replace || with && in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:281:48: replace || with && in M<'a, 'p, 't>::raw_op`) Only slot 0 of an allocation of `n` slots may be resized.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc, fr: Free]() -> Int {
    let k = K {};
    let p = alloc_raw<Int>[al](2usize);
    let ok = unsafe { resize_raw[al](ptr_offset(p, 1usize), 2usize, 4usize) };
    let n = if ok { 4usize } else { 2usize };
    unsafe { free_raw[fr](p, n); };
    0
}
