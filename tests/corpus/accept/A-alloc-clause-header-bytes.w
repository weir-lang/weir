// corpus.md §5.K.51 A-alloc-clause-header-bytes ✅ R-UnsafeOpaque: an allocator's clause may write its own storage's bytes before, between and after the blocks it lent: only a lent byte is the allocation's
// Each `alloc` writes byte 0 and the byte at its bump, then hands out the 8 bytes after it: the writes land at 0, 8; 0, 24 (just past `[16, 24)`); 0, 40 (past both blocks), each below, at the end of or past a live lease. (kills `leased_byte`'s lower bound, its `&&` and its end `o + s`)
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
handler Hdr(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let base = unsafe { bytes_storage(&mut *self.buf) };
        unsafe { ptr_write(base, 1u8); ptr_write(ptr_offset(base, self.used), 2u8) };
        self.used = self.used +% 8usize;
        unsafe { mem_from_ptr(bump_alloc(base, &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let b = array_repeat(0u8, 64);
    with o = Hdr(array_view_mut(&mut b), 8usize) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](8usize);
        let z = alloc_raw<u8>[o](8usize);
        1
    }
}
