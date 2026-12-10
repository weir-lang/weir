// corpus.md §5.K.33 A-raw-ptr-mut-bytes ✅ `ptr_mut` of a raw slot holding `Bytes[2]` is a `&mut Bytes` a byte write takes; `ptr_ref` reads it back
// (kills `src/interp/raw.rs:219:32: replace == with != in M<'a, 'p, 't>::raw_op`) `byte_set` needs a writing borrow (`span_mut_arg`): the mutant makes `ptr_mut`'s borrow shared and the write ill-formed. Value 7.
//~ OUTCOME value 7
fn main[al: Alloc, fr: Free, pn: Panic]() -> u8 {
    let p = alloc_raw<Bytes[2]>[al](1usize);
    unsafe { ptr_write(p, bytes_new(2)); };
    let v = unsafe {
        byte_set[pn](ptr_mut(p), 1usize, 7u8);
        byte_at[pn](ptr_ref(p), 1usize)
    };
    unsafe { let b = ptr_read(p); free_raw[fr](p, 1usize); };
    v
}
