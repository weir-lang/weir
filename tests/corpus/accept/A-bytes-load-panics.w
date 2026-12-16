// corpus.md §5.Z.1 A-bytes-load-panics ✅ R-PanicSite: `load_le<u32>[p]` at 4 of a `Array[8] u8` fits exactly; `store_be<u32>[p]` at `usize::MAX - 2` does not, though `at + 4` would wrap to 1: the run halts at the program's `Panic` (decision 3899)
// The bound is tested as `at <= len` and `4 <= len - at`, which cannot overflow, in the interpreter and natively.
//~ OUTCOME halt "window out of bounds"
//~ TRACE fatal:window out of bounds
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let w = load_le<u32>[p](array_view(&b), 4);
    store_be<u32>[p](array_view_mut(&mut b), 18446744073709551613usize, 1u32);
    if w == 0u32 { 1 } else { 0 }
}
