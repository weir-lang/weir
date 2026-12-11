// corpus.md §5.K.153 A-realloc-raw-memory-returned ✅ R-UnsafeScope: three `realloc_raw`s of an 8 Mi-slot `u64` allocation through the root: each returns what the moved-from allocation counted against the memory limit (value 1)
// (kills `src/interp/raw.rs:714:18: replace -= with += in M<'a, 'p, 't>::realloc_moved`) Decision 1420: the slots move to a new allocation, and the old one stops counting. 2^23 slots of 8 bytes count 2^26 bytes, so each move peaks at 2^27, half the 2^28-byte limit; a mutant that counts the old allocation again holds 2^26 more after each move and exhausts the limit by the third.
//~ OUTCOME value 1
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<u64>[al](8388608usize);
    unsafe { ptr_write(p, 1u64) };
    let q = unsafe { realloc_raw[al](p, 8388608usize, 8388608usize) };
    let r = unsafe { realloc_raw[al](q, 8388608usize, 8388608usize) };
    let s = unsafe { realloc_raw[al](r, 8388608usize, 8388608usize) };
    let x = if unsafe { ptr_read(s) } == 1u64 { 1 } else { 0 };
    unsafe { free_raw[al](s, 8388608usize) };
    x
}
