// corpus.md §5.K.42 A-raw-alloc-counts-element-bytes ✅ a raw allocation counts its slots' bytes against the memory limit, its element's size each: three live `u32` allocations of 2^24 slots hold 192 MiB, under the 2^28-byte limit (value 3)
// Decision 14041: the limit stands for the program's memory, so a `u32` slot counts its 4 bytes; counted as a 16-byte value slot each, the second allocation would pass the limit. (kills `new_raw` counting `SLOT_BYTES` a slot)
//~ OUTCOME value 3
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<u32>[al](16777216usize);
    let q = alloc_raw<u32>[al](16777216usize);
    let r = alloc_raw<u32>[al](16777216usize);
    unsafe { ptr_write(r, 3u32) };
    let x = unsafe { ptr_read(r) };
    unsafe { free_raw[al](p, 16777216usize) };
    unsafe { free_raw[al](q, 16777216usize) };
    unsafe { free_raw[al](r, 16777216usize) };
    if x == 3u32 { 3 } else { 0 }
}
