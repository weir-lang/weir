// corpus.md §5.K.28 A-raw-ptr-slice-static-bytes ✅ value 98: `ptr_slice` of a pointer into a `b"…"` literal's static bytes makes a shared view of them; only a writing view needs writable storage
// `slice_ptr(s)` is the address of the literal's bytes, which no one may write (`raw`, decision 4298); the shared `ptr_slice` of 2 bytes reads `b"ab"`'s second byte, `b'b'`.
//~ OUTCOME value 98
fn main[p: Panic]() -> u8 {
    let s = b"abc";
    let v = unsafe { ptr_slice(slice_ptr(s), 2usize) };
    byte_at[p](v, 1usize)
}
