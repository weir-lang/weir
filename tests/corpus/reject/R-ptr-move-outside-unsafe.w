// corpus.md §5.W.2 R-ptr-move-outside-unsafe ❌ R-UnsafeScope: `ptr_move` is an `unsafe` built-in, as `ptr_copy` is (decision 3900)
// Moving slots leaves the source uninitialised for a non-copy `T` and overwrites the destination without destroying it, `unsafe` code's obligations. Unchecked, the move itself is sound: slot 1 holds 7 afterwards.
//~ ERROR R-UnsafeScope @9
//~ UNCHECKED outcome
fn main[al: Alloc, f: Free]() -> Int {
    let b = alloc_raw<Int>[al](2usize);
    unsafe { ptr_write(b, 7); };
    unsafe { ptr_write(ptr_offset(b, 1usize), 3); };
    ptr_move(b, ptr_offset(b, 1usize), 1usize);
    let x = unsafe { ptr_read(ptr_offset(b, 1usize)) };
    unsafe { free_raw[f](b, 2usize) };
    x
}
