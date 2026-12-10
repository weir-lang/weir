// corpus.md §5.K.199 A-ptr-foreign-tag-null-align ✅ R-Provenance: a foreign pointer leaves no mark bit free, so `ptr_tag(p, 0)` keeps it; a null `u64` pointer leaves 3, and `ptr_align_offset` of it tagged 3 counts from address 3
// (kills `src/interp/raw.rs:558:21: delete match arm FOREIGN_ALLOC in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:618:21: delete match arm NO_ALLOC in M<'a, 'p, 't>::raw_op`; decision 5105) The interpreter holds no allocation for either pointer (R-Provenance clauses 2, 4): a foreign pointer's alignment is 1 and its address its slot, 4100, padded 4 to 8-alignment; a null pointer is address 0 with its pointee's alignment free, so tagged 3 it pads 5. Value 5 + 4·10 + 3·100 + 0·1000.
//~ OUTCOME value 345
fn main() -> usize {
    let p = ptr_from_addr<u8>(4100usize);
    let q = unsafe { ptr_tag(p, 0usize) };
    let z = unsafe { ptr_tag(ptr_null<u64>(), 3usize) };
    ptr_align_offset(z, 8usize) +% ptr_align_offset(q, 8usize) *% 10usize +% ptr_tag_of(z) *% 100usize +% ptr_tag_of(q) *% 1000usize
}
