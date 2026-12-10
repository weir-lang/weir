// corpus.md §5.V A-ptr-tag-mark-bit ✅ R-Provenance: a mark bit set below an `Int` slot's alignment and cleared again keeps the pointer's allocation, slot and region (decision 2001)
// `ptr_tag(p, 1)` marks the pointer, `ptr_tag_of` reads the mark back, and `ptr_tag(q, 0)` gives the pointer the read goes through: value 7 + 1 = 8, interpreted and natively (`llvm.ptrmask` keeps provenance).
//~ OUTCOME value 8
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 7) };
    let q = unsafe { ptr_tag(p, 1usize) };
    let t = ptr_tag_of(q);
    let n = ptr_is_null(q);
    let u = unsafe { ptr_tag(q, 0usize) };
    let v = unsafe { ptr_read(u) };
    unsafe { free_raw[fr](u, 1usize) };
    if n { 0 } else { v +% wrap<usize, Int>(t) }
}
