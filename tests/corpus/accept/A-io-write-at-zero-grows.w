// corpus.md §5.K.26 A-io-write-at-zero-grows ✅ a zero-length `write_at` changes nothing, even past the end: a read after a zero-length write at 3 finds an empty file (value 0)

//~ OUTCOME value 0
fn main[sy: Sys]() -> Int {
    let empty: Bytes[0] = bytes_new(0);
    let dst: Bytes[4] = bytes_new(4);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Bytes[1] = bytes_new(1);
            let named = byte_put(&mut name, 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, &name, 15)) {
                Ok(fd) => {
                    sys_run[sy](op_write_at(&fd, &empty, 3usize));
                    let r = sys_run[sy](op_read_at(&fd, &mut dst, 0usize));
                    sys_run[sy](op_close(fd));
                    match r { Ok(n) => { if n == 0usize { 0 } else { if n == 3usize { 3 } else { 9 } } }, Err(e) => e }
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
