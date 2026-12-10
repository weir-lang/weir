// corpus.md §5.W.23 R-alloc-raw-align-below-elem ❌ W-Align: a raw block's alignment operand is at least its element's alignment: 4 is below `u64`'s 8, and 32 below an `align(64)` struct's 64, for `resize_raw` as for `alloc_raw`
// Decision 9560 (W-Align clause 5): an operand below the element's would ask for less than every slot needs, and the block would be allocated at the element's alignment anyway; it is W-Align at the operand, as `align(N)` below the natural alignment is not (it changes nothing there, A-align-below-natural), because an operand is written only to raise the block's.
//~ ERROR W-Align @7
//~ ERROR W-Align @9
struct Line: forget copy align(64) { w: u64 }
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<u64>[al](4usize, 4usize);
    let q = alloc_raw<Line>[al](2usize);
    let grown = unsafe { resize_raw[al](q, 2usize, 4usize, 32usize) };
    0
}
