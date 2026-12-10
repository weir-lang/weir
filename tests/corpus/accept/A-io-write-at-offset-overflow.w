// corpus.md §5.K.26 A-io-write-at-offset-overflow ✅ a `write_at` whose end passes `i64::MAX` fails with `EINVAL` as `pwrite` does (value 22), instead of growing the file

//~ OUTCOME value 22
fn main[sy: Sys]() -> Int {
    let src: Bytes[1] = bytes_new(1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Bytes[1] = bytes_new(1);
            let named = byte_put(&mut name, 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, &name, 15)) {
                Ok(fd) => {
                    let r = sys_run[sy](op_write_at(&fd, &src, 18446744073709551615usize));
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
