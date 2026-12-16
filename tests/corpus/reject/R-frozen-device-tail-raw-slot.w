// corpus.md §5.S.6 R-frozen-device-tail-raw-slot ❌ W-Type: an unrelated `let`; unchecked, a shared `ptr_ref` of a raw block's last slot is read after `op_fstat` put its 128-byte record through a writing view of all 129 slots
// Without the `let`, the checker accepts it: the view and the borrow come from the user's raw pointer, which R-Loan does not follow, so the read is the obligation of the `unsafe` code that made them (design decision 65), as `raw`'s are. Unchecked, a device write through a `&mut` operand counts as writing all of it, past what it put (R-Sys clause 3, decision 7776): `device_write` stamps the view's initialised slots after the record, here the one slot 128, so its read is frozen-referent. Had the slots searched ended short of the view, slot 128 would read as unwritten: `value 0`.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys, al: Alloc, pn: Panic]() -> u8 {
    let p: Ptr[_] u8 = alloc_raw<u8>[al](129usize);
    let bad: Bool = 1;
    let z: Array[129] u8 = array_repeat(0u8, 129);
    copy_bytes[pn](unsafe { ptr_slice_mut(p, 129usize) }, array_view(&z));
    let e = unsafe { ptr_ref(ptr_offset(p, 128usize)) };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = sys_run[sy](op_fstat(&d, unsafe { ptr_slice_mut(p, 129usize) }));
            let c = sys_run[sy](op_close(d));
            ()
        },
        Err(x) => ()
    };
    let x = *e;
    unsafe { free_raw[al](p, 129usize) };
    x
}
