// corpus.md §5.K.51 A-root-alloc-max-memory ✅ R-UnsafeOpaque: the root serves a request of exactly the memory limit (2^28 bytes): a block counts against no limit until its bytes are written
// (kills `root_storage_op`'s `size > MAX_MEMORY`)
//~ OUTCOME value 1
fn main[al: Alloc]() -> Int {
    let m = al.alloc(unsafe { layout_array<u8>(268435456usize) });
    al.free(m);
    1
}
