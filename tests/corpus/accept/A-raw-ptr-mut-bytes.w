// corpus.md §5.K.33 A-raw-ptr-mut-bytes ✅ `ptr_mut` of a raw slot holding `Array[2] u8` is a `&mut Slice u8` a byte write takes; `ptr_ref` reads it back
// (kills `src/interp/raw.rs:219:32: replace == with != in M<'a, 'p, 't>::raw_op`) `byte_set` needs a writing borrow (`span_mut_arg`): the mutant makes `ptr_mut`'s borrow shared and the write ill-formed. Value 7.
//~ OUTCOME value 7
fn main[al: Alloc, fr: Free, pn: Panic]() -> u8 {
    let p = alloc_raw<Array[2] u8>[al](1usize);
    unsafe { ptr_write(p, array_repeat(0u8, 2)); };
    let v = unsafe {
        byte_set[pn](array_view_mut(ptr_mut(p)), 1usize, 7u8);
        byte_at[pn](array_view(ptr_ref(p)), 1usize)
    };
    unsafe { let b = ptr_read(p); free_raw[fr](p, 1usize); };
    v
}
