// corpus.md §5.W.23 R-realloc-raw-align-dropped ❌ R-Linear: `k` is never consumed; unchecked, `realloc_raw` of a block allocated at 64 bytes, written without its alignment, fires the `raw` monitor
// Decision 9560 (W-Align clause 6): `realloc_raw` restates the block's alignment as it restates its length; written without the operand it states `u64`'s 8, and natively it would move the slots to a block aligned only to that, so a program masking the low address bits would read differently in `weir run` and natively. The monitor compares the statement with the alignment the block was placed at.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc]() -> Int {
    let k = K {};
    let p = alloc_raw<u64>[al](8usize, 64usize);
    let q = unsafe { realloc_raw[al](p, 8usize, 16usize) };
    unsafe { free_raw[al](q, 16usize) };
    0
}
