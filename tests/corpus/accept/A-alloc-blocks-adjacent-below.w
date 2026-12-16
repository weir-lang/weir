// corpus.md §5.K.51 A-alloc-blocks-adjacent-below ✅ R-UnsafeOpaque: an allocator that hands out its storage downwards places a block that ends where a live one starts: the two touch without overlapping
// `x` is `[8, 16)` and `y` is `[0, 8)`. (kills `lease`'s overlap test `o < index + size` as `<=`)
//~ OUTCOME value 1
handler Down(mut buf: &mut Slice u8, mut top: usize) for Alloc {
    tail alloc(l: Layout) {
        self.top = self.top -% l.size;
        unsafe { mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), self.top), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let b = array_repeat(0u8, 64);
    with o = Down(array_view_mut(&mut b), 16usize) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](8usize);
        1
    }
}
