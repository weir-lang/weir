// corpus.md §5.W.25 A-bytes-read-after-destroy-raw-elem ✅ value 3: `destroy_raw` of a byte array's first element, through the pointer `slice_ptr` took from its view, leaves the others readable by the byte built-ins
// `destroy_raw(q)` runs `u8`'s (empty) glue on `a[0]` and leaves it uninitialised; `byte_at` of element 2 reads only that byte. The interpreter holds `a` as values from the `destroy_raw` on (`Obj::set_elem`), and a byte built-in reads each element of its range from them (`elem_bytes`).
//~ OUTCOME value 3
fn main[p: Panic]() -> Int {
    let a = [1u8, 2u8, 3u8];
    let q = slice_ptr(array_view_mut(&mut a));
    unsafe { destroy_raw(q) };
    from<u8, Int>(byte_at[p](array_view(&a), 2usize))
}
