// corpus.md §5.K.42 R-raw-freed-field-bytes ❌ W-Type: an unrelated `let`; unchecked, a `slice` of a field of a value in a raw slot is read after `free_raw` (accepted inside `unsafe`, where the raw monitor is the guard)
// Decision 569: freeing a raw allocation frees the inline objects its slots hold, leaving tombstones ended by the raw monitor; the view reaches the field's byte array directly, so that tombstone reports it.
//~ ERROR W-Type @7
//~ UNCHECKED violation raw
struct Big: forget { b: Array[4] u8 }
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let bad: Bool = 1;
    let q = alloc_raw<Big>[al](1usize);
    unsafe {
        ptr_write(q, Big { b: array_repeat(0u8, 4) });
        let rb = ptr_ref(q);
        let s = slice[p](array_view(&rb.b), 0, 4);
        free_raw[f](q, 1usize);
        from<u8, Int>(byte_at[p](s, 0))
    }
}
