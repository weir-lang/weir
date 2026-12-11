// corpus.md §5.K.42 R-raw-alloc-element-bytes-past-limit ❌ W-Type: an unrelated `let`; unchecked, one `alloc_raw` of 2^15 + 1 slots of an 8 KiB array counts 2^28 + 8192 bytes, past the memory limit, and ends the run (memory limit)
// Decision 14041: a slot counts its element's size, so the allocation counts one slot more than the limit, for 64 fuel units; counted as a 16-byte value slot each it would count 512 KiB, and the run would end with its value. (kills `new_raw`'s `elem.saturating_mul(len)`)
//~ ERROR W-Type @6
//~ UNCHECKED inconclusive memory
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    let p = alloc_raw<Array[1024] u64>[al](32769usize);
    unsafe { free_raw[al](p, 32769usize) };
    0
}
