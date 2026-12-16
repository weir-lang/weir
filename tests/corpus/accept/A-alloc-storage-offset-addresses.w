// corpus.md §5.K.51 A-alloc-storage-offset-addresses ✅ R-UnsafeOpaque: storage over bytes from offset 3 of a buffer has its addresses from the buffer's base: a bump aligns to it, adjacent blocks do not overlap, and an arena chunk placed on it at offset 29 is 16-aligned, its allocations 16-aligned past its header (trace `13, 13, 13, 0`)
// `bytes_storage` of `slice_mut(&mut b, 3, 8192)` is a block at byte 3 of `b`'s 16-aligned base, so `ptr_align_offset` of its first byte to 16 is 13. Two 8-byte blocks at 0 and 8 touch without overlapping; the arena's 16-aligned chunk is bumped to offset 29, address 32, and the arena's first allocation, past the 16-byte chunk header, is at address 48. (kills `block_addr`, `block_base`, its byte array arm and its sum `block_base(l.block) + l.off`, and `fitted`'s alignment test)
//~ OUTCOME value 1
//~ TRACE 13, 13, 13, 0
use std::alloc::{bump_alloc};
handler Off(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let base = unsafe { bytes_storage(&mut *self.buf) };
        if unsafe { ptr_align_offset(base, 16usize) } == 13usize { event("13") } else { event("other") };
        unsafe { mem_from_ptr(bump_alloc(base, &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[p: Panic]() -> Int {
    let b = array_repeat(0u8, 8192);
    let s = slice_mut[p](array_view_mut(&mut b), 3, 8192);
    with o = Off(s, 0usize) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](8usize);
        let a = arena[o]();
        with a {
            let z = alloc_raw<u8>[a.alloc](1usize);
            if unsafe { ptr_align_offset(z, 16usize) } == 0usize { event("0") } else { event("other") }
        };
        destroy a;
        1
    }
}
