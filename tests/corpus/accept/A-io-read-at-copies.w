// corpus.md §5.K.26 A-io-read-at-copies ✅ `read_at` copies the file's bytes from `off` into the buffer: a byte written at 0 reads back as 7 (value 7)

//~ OUTCOME value 7
fn main[sy: Sys, p: Panic]() -> Int {
    let src: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut src), 0, 7u8);
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    sys_run[sy](op_write_at(&fd, array_view(&src), 0usize));
                    sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize));
                    sys_run[sy](op_close(fd));
                    if byte_at[p](array_view(&dst), 0) == 7u8 { 7 } else { 0 }
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
