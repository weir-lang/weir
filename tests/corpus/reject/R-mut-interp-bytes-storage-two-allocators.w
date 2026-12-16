// corpus.md §5.K.194 R-mut-interp-bytes-storage-two-allocators ❌ W-Type: an unrelated `let`; unchecked, an allocator over a buffer another live allocator already serves from gets a block of its own region, whose slots are its own: a byte only the other wrote reads as uninitialised (decision 3886)
// `bytes_storage` gives the same block for the same range only while it lives in the asking allocator's region at the same address; `h2`'s request finds `h1`'s block live but in another region. `h1`'s clause writes byte 63 of its storage, `h2`'s reads it, and their blocks, at 0 and 8, do not overlap. (kills `src/interp/raw.rs:462:40: replace && with || in M<'a, 'p, 't>::raw_op`, as of 5b904ecd, which hands `h2` `h1`'s block, where byte 63 holds 7: trace `w, kept`)
//~ ERROR W-Type @23
//~ UNCHECKED violation raw
use std::alloc::{bump_alloc};
handler C(mut buf: &mut Slice u8, mut used: usize, first: Bool) for Alloc {
    tail alloc(l: Layout) {
        unsafe {
            let base = bytes_storage(&mut *self.buf);
            if self.first {
                ptr_write(ptr_offset(base, 63usize), 7u8);
                event("w")
            } else {
                if ptr_read(ptr_offset(base, 63usize)) == 7u8 { event("kept") } else { event("lost") }
            };
            mem_from_ptr(bump_alloc(base, &mut self.used, &l), l.size)
        }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let bad: Bool = 1;
    let buf = array_repeat(0u8, 64);
    with h1 = C(array_view_mut(&mut buf), 0usize, true) {
        let x = alloc_raw<u8>[h1](1usize);
        with h2 = C(array_view_mut(&mut buf), 8usize, false) {
            let y = alloc_raw<u8>[h2](1usize);
            1
        }
    }
}
