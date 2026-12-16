// corpus.md §5.K.196 R-mut-gate-slice-bytes-of-mut ❌ W-Type: a shared reborrow `&*s` of a `&mut Slice u8` is a `&Slice u8`; unchecked, the view it makes is shared still, so a byte write through it is ill-formed
// (kills `src/interp/raw.rs:706:21: delete field write from struct Access expression in M<'a, 'p, 't>::raw_op`, as of 84896eb4, under which the view kept the `&mut` slice's write access and the unchecked run wrote 9 through it, value 9)
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main[al: Alloc, fr: Free, p: Panic]() -> Int {
    let q = alloc_raw<u8>[al](2usize);
    unsafe { ptr_write(q, 1u8); ptr_write(ptr_offset(q, 1usize), 2u8) };
    let s = unsafe { ptr_slice_mut(q, 2usize) };
    let v: &Slice u8 = &*s;
    byte_set[p](v, 0, 9u8);
    let b = unsafe { ptr_read(q) };
    unsafe { free_raw[fr](q, 2usize) };
    wrap<u8, Int>(b)
}
