// corpus.md §5.S.2 R-frozen-device-tail-elem-borrow ❌ R-Loan: a borrow of a buffer's last byte, read after `op_fstat` wrote its record at the buffer's start through `&mut`, far short of that byte
// `array_view_mut(&mut b)` ends `last`'s loan (R-Loan). Unchecked, a device write through a `&mut` operand counts as writing all of it, past the bytes it put (R-Sys clause 3, decision 7776; `device_write` stamps the unused tail), so the read of byte 255 is frozen-referent. Had the tail been stamped from the wrong offset, byte 255 would read as unwritten: `value 0`.
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u8 {
    let b: Array[256] u8 = array_repeat(0u8, 256);
    let last = array_ref(&b, 255usize);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = sys_run[sy](op_fstat(&d, array_view_mut(&mut b)));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => ()
    };
    *last
}
