// corpus.md §5.K.52 A-raw-typed-align-offset ✅ R-UnsafeScope: `ptr_align_offset` of a typed allocation's element counts from its arena chunk, `layout_array` multiplies, `layout_new(24, 8)` is valid
// (kills `src/interp/raw.rs:103:9: replace M<'a, 'p, 't>::ptr_addr -> usize with 0`, `src/interp/raw.rs:104:49` (`+` to `-`, `*`), `src/interp/raw.rs:104:57` (`+` to `-`, `*`), `src/interp/raw.rs:104:61` (`*` to `+`, `/`), `src/interp/raw.rs:350:21: delete match arm RawOp::LayoutArray in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:361:40: replace <= with > in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:362:20: delete ! in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:362:48: delete ! in M<'a, 'p, 't>::raw_op`) Element 1 of the `u16`s sits at byte 26 of the chunk (16-byte header, 8 bytes for `x`, 2): pads 1 to 3-alignment and 38 to 64-alignment; `layout_array<u16>(5)` is 10 bytes.
//~ OUTCOME value 2410062
fn main[al: Alloc]() -> usize {
    let a = arena[al]();
    with a {
        let x = alloc_raw<u8>[a.alloc](3usize);
        let p = alloc_raw<u16>[a.alloc](4usize);
        let q = ptr_offset(p, 1usize);
        let s = unsafe { layout_array<u16>(5usize) };
        let n = unsafe { layout_new(24usize, 8usize) };
        ptr_align_offset(q, 4usize) +% ptr_align_offset(q, 16usize) *% 10usize +% s.size *% 1000usize +% n.size *% 100000usize
    }
}
