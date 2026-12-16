// corpus.md §5.K.196 A-bytes-local-view-ptr-aligned ✅ value 13: a byte array local sits at a 16-aligned address, so byte 3 of its view is 13 bytes short of the next 16-byte boundary
// The interpreter models a local byte array's base at 16, as native code aligns its `alloca` (`bytes_base_at`, `Layouts::bytes_blob`); the pointer `slice_ptr` takes from its view stands for that address (`ptr_addr`), not for one aligned only to the element's 1 byte.
//~ OUTCOME value 13
fn main() -> usize {
    let a: Array[32] u8 = array_repeat(0u8, 32);
    let p = ptr_offset(slice_ptr(array_view(&a)), 3usize);
    ptr_align_offset(p, 16usize)
}
