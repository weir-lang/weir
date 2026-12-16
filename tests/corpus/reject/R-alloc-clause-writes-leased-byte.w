// corpus.md §5.K.51 R-alloc-clause-writes-leased-byte ❌ W-Type: an unrelated `let`; unchecked, an allocator's clause writes the first byte of a block it lent to a live allocation
// The first `alloc` lends `[16, 24)`; the second writes byte 16. (kills `leased_byte` as `false`, its lower bound `o <= index` and its end `index < o + s`)
//~ ERROR W-Type @16
//~ UNCHECKED violation raw
use std::alloc::{bump_alloc};
handler Bad(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let base = unsafe { bytes_storage(&mut *self.buf) };
        if self.used > 16usize { unsafe { ptr_write(ptr_offset(base, 16usize), 9u8) } } else { () };
        unsafe { mem_from_ptr(bump_alloc(base, &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let bad: Bool = 1;
    let b = array_repeat(0u8, 64);
    with o = Bad(array_view_mut(&mut b), 16usize) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](8usize);
        1
    }
}
