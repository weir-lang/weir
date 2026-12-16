// corpus.md §5.K.51 R-alloc-block-overrun ❌ W-Type: an unrelated `let`; unchecked, a bump allocator over 16 bytes makes a 16-byte block at byte 8
// The block's bytes are checked where `mem_from_ptr` makes it (decision 668). (kills `mem_from_ptr`'s bound `size > len - index`)
//~ ERROR W-Type @12
//~ UNCHECKED violation raw
use std::alloc::{bump_alloc};
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let bad: Bool = 1;
    let b = array_repeat(0u8, 16);
    with o = Bump(array_view_mut(&mut b), 0usize) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](16usize);
        1
    }
}
