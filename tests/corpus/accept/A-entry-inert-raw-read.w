// corpus.md §5.K.28 A-entry-inert-raw-read ✅
// `ptr_read` runs no code but its own and writes no field, so it is inert and an entry-fact argument may contain it; the raw-op mutant (facts.rs 1176) would refuse it. Value 8.
//~ OUTCOME value 8
fn f(i: u32, n: u32) -> u32 requires i < 10u32 { add_proved(i, 1u32) +% n }
fn main[al: Alloc, fr: Free]() -> u32 {
    let p = alloc_raw<u32>[al](1usize);
    let r = unsafe { ptr_write(p, 4u32); f(3u32, ptr_read(p)) };
    unsafe { free_raw[fr](p, 1usize); };
    r
}
