// corpus.md §5.K.26 A-io-read-at-offset-overflow ✅ a `read_at` whose end passes `i64::MAX` fails with `EINVAL` as `pread` does (value 22), instead of reading nothing

//~ OUTCOME value 22
fn main[sy: Sys]() -> Int {
    let dst: Bytes[1] = bytes_new(1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Bytes[1] = bytes_new(1);
            let named = byte_put(&mut name, 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, &name, 15)) {
                Ok(fd) => {
                    let r = sys_run[sy](op_read_at(&fd, &mut dst, 18446744073709551615usize));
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
