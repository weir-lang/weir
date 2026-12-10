// corpus.md §5.K.196 A-mut-gate-array-borrow-access ✅ R-Array: `array_mut(&mut a, i)` is a writing borrow of the element, which `byte_set` writes through, and `array_view_mut(&mut a)` a writing view, which `slice_bytes_mut` takes
// (kills `src/interp/array.rs:107:57: replace == with != in M<'a, 'p, 't>::array_op` and `src/interp/array.rs:122:53: replace == with != in M<'a, 'p, 't>::array_op`, as of 84896eb4, under which the run made `array_mut`'s borrow and `array_view_mut`'s view shared ones and ended ill-formed: "a byte write through a shared borrow", "`slice_bytes_mut` takes a `&mut` slice") Element 1 of `a` gets 5 and byte 1 of `w` 9: value 5 + 90.
//~ OUTCOME value 95
fn main[p: Panic]() -> Int {
    let a: Array[2] Bytes[2] = [bytes_new(2), bytes_new(2)];
    byte_set[p](array_mut(&mut a, 1usize), 0, 5u8);
    let w = [1u8, 2u8, 3u8];
    let m = slice_bytes_mut(array_view_mut(&mut w));
    byte_set[p](m, 1, 9u8);
    from<u8, Int>(byte_at[p](array_ref(&a, 1usize), 0usize)) +% from<u8, Int>(array_get(&w, 1usize)) *% 10
}
