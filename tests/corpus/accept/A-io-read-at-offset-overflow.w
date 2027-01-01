// corpus.md §5.K.26 A-io-read-at-offset-overflow ✅ a `read_at` whose end passes `i64::MAX` fails with `EINVAL` as `pread` does (value 22), instead of reading nothing

//~ OUTCOME value 22
fn main[sy: Sys]() -> Int {
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let r = sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 18446744073709551615usize));
                    sys_run[sy](op_close(fd));
                    match r { Ok(n) => 0, Err(e) => e }
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
