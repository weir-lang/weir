// corpus.md §5.K.51 R-alloc-chunk-address-past-16 ❌ W-Type: an unrelated `let`; unchecked, an arena chunk over bytes from offset 3 of a buffer has its addresses from the buffer's base also past 16-byte alignment, and a read of an uninitialised slot follows when its first allocation is 64-aligned
// The buffer's base is modelled at address 16 (decision 3871), so the chunk is placed at offset 29 of the storage, address 48, and its first allocation is at 64; a chunk's address taken from 0 would put it at 16, and nothing would be read. (kills `block_base`'s `Lease` arm, which only an alignment past 16 tells apart; re-blessed for decision 3871: was address 32, first allocation at 48)
//~ ERROR W-Type @12
//~ UNCHECKED violation raw
use std::alloc::{bump_alloc};
handler Off(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[p: Panic]() -> Int {
    let bad: Bool = 1;
    let b = array_repeat(0u8, 8192);
    let s = slice_mut[p](array_view_mut(&mut b), 3, 8192);
    with o = Off(s, 16usize) {
        let a = arena[o]();
        let r = with a {
            let z = alloc_raw<u8>[a.alloc](1usize);
            if unsafe { ptr_align_offset(z, 64usize) } == 0usize { unsafe { ptr_read(z) } } else { 0u8 }
        };
        destroy a;
        1
    }
}
