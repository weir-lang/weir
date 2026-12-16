// corpus.md §5.Z.1 A-bytes-load-vector-panics ✅ R-PanicSite: `load_le<Simd[4] u32>[p]` at 16 of a `Array[32] u8` fits exactly; `load_be<Simd[4] u32>[p]` at 17 does not, though its first lane would: the run halts at the program's `Panic` with the scalar window's message (decision 7410)
// The bound is the whole vector's sixteen bytes, tested as `at <= len` and `16 <= len - at`, in the interpreter and natively.
//~ OUTCOME halt "window out of bounds"
//~ TRACE fatal:window out of bounds
fn main[p: Panic]() -> Int {
    let b: Array[32] u8 = array_repeat(0u8, 32);
    let v = load_le<Simd[4] u32>[p](array_view(&b), 16);
    let w = load_be<Simd[4] u32>[p](array_view(&b), 17);
    if mask_all(simd_eq(v, w)) { 1 } else { 0 }
}
