// corpus.md §5.K.51 R-alloc-overlapping-blocks ❌ W-Type: an unrelated `let`; unchecked, an allocator hands out byte 5 of its storage twice, and the 1-byte block placed there overlaps the live 8-byte one
// The second lease `[5, 6)` starts where `[5, 13)` starts. (kills `lease`'s overlap test `index < o + s && o < index + size`)
//~ ERROR W-Type @11
//~ UNCHECKED violation raw
handler Same(mut buf: &mut Slice u8) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), 5usize), l.size) } }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let bad: Bool = 1;
    let b = array_repeat(0u8, 64);
    with o = Same(array_view_mut(&mut b)) {
        let x = alloc_raw<u8>[o](8usize);
        let y = alloc_raw<u8>[o](1usize);
        1
    }
}
