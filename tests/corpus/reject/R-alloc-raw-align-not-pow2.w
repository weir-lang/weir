// corpus.md §5.W.23 R-alloc-raw-align-not-pow2 ❌ W-Align: a raw block's alignment operand is a literal or `usize` `const` power of two up to the page: 48 is no power of two, `a` is a local, not a constant, and 8192 is past the page (4096)
// Decision 9560 (W-Align clause 5): the operand is fixed where the program is checked, as `align(N)` is, so native code passes it to `alloc` as a constant and every `realloc_raw` of the block can restate it; each is W-Align at the operand.
//~ ERROR W-Align @9
//~ ERROR W-Align @11
//~ ERROR W-Align @12
//~ UNCHECKED ill-formed
fn main[al: Alloc]() -> Int {
    let a = 64usize;
    let p = alloc_raw<u64>[al](4usize, 48usize);
    let q = alloc_raw<u8>[al](4usize);
    let r = unsafe { realloc_raw[al](q, 4usize, 8usize, a) };
    let s = alloc_raw<u8>[al](4usize, 8192usize);
    0
}
