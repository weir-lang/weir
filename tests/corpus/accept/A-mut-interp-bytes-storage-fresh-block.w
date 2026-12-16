// corpus.md §5.K.194 A-mut-interp-bytes-storage-fresh-block ✅ R-UnsafeScope: two allocators in turn over one buffer: the second's `bytes_storage` is a block of its own region, not the first's, which ended with its region (decision 3886)
// Each `with` bumps a byte from offset 0 of `buf`, writes it and reads it back: 7 then 8 (value 15). (kills `src/interp/raw.rs:462:72: replace && with || in M<'a, 'p, 't>::raw_op`, as of 5b904ecd, which takes the first allocator's freed block back since it lies at the same address)
//~ OUTCOME value 15
use std::alloc::{bump_alloc};
handler B(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let buf = array_repeat(0u8, 64);
    let a = with h = B(array_view_mut(&mut buf), 0usize) {
        let x = alloc_raw<u8>[h](1usize);
        unsafe { ptr_write(x, 7u8); ptr_read(x) }
    };
    let b = with h = B(array_view_mut(&mut buf), 0usize) {
        let x = alloc_raw<u8>[h](1usize);
        unsafe { ptr_write(x, 8u8); ptr_read(x) }
    };
    from<u8, Int>(a) +% from<u8, Int>(b)
}
