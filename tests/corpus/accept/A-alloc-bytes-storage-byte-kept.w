// corpus.md §5.K.52 A-alloc-bytes-storage-byte-kept ✅ R-UnsafeScope: an allocator over byte array writes a byte of its block, reads it back at its next `alloc`, takes the one-past-the-end address, and aligns its bump
// (kills `src/interp/raw.rs:73:29` (`<` to `>`, `==`), `src/interp/raw.rs:103:9: replace M<'a, 'p, 't>::ptr_addr -> usize with 0`, `src/interp/raw.rs:105:40: replace + with * in M<'a, 'p, 't>::ptr_addr`, `src/interp/raw.rs:341:34: replace - with + in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:393:26` (`>` to `==`, `>=`), `src/interp/raw.rs:324:34: delete ! in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:324:75: replace == with != in M<'a, 'p, 't>::raw_op`) `bytes_storage` names the same block at each call, whose slots are made at its first write; `Big` after the 1-byte `Small` is padded to offset 8; `mem_from_ptr` takes the 0 bytes at byte 64 of 64 (value 2, trace `kept`).
//~ OUTCOME value 2
//~ TRACE kept
// The receiver is exclusive: a `shared` one reaches `*self.buf` through its state, where `&mut *self.buf` writes through an `&mut` that is a shared borrow there (W-Type, decision 7711).
use std::alloc::{bump_alloc};
struct Small: forget { b: u8 }
struct Big: forget { n: Int }
handler P(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        unsafe {
            let base = bytes_storage(&mut *self.buf);
            let end = mem_from_ptr(ptr_offset(base, bytes_len(&*self.buf)), 0usize);
            discard end;
            if self.used == 0usize {
                ptr_write(ptr_offset(base, 63usize), 7u8)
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
    let buf = array_repeat(0u8, 64);
    with p = P(array_view_mut(&mut buf), 0usize) {
        let s = new[p] Small { b: 1u8 };
        let g = new[p] Big { n: 2 };
        let v = g.n;
        destroy s;
        destroy g;
        v
    }
}
