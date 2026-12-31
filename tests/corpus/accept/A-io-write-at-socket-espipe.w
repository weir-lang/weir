// corpus.md §5.R.6 A-io-write-at-socket-espipe ✅ `write_at` and `read_at` on a connection fail with `ESPIPE` (29) as `pwrite`/`pread` do, and an offset past `i64::MAX` is `EINVAL` (22) first, in their order (decision 560)
//~ OUTCOME value 292922
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => 1, Err(e) => e }
}
fn main[sy: Sys]() -> Int {
    let b: Array[1] u8 = array_repeat(0u8, 1);
    let back: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(c) => {
                let w = code(sys_run[sy](op_write_at(&c, array_view(&b), 0usize)));
                let r = code(sys_run[sy](op_read_at(&c, array_view_mut(&mut back), 0usize)));
                let x = code(sys_run[sy](op_write_at(&c, array_view(&b), 18446744073709551615usize)));
                sys_run[sy](op_close(c));
                sys_run[sy](op_close(l));
                w *% 10000 +% r *% 100 +% x
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
