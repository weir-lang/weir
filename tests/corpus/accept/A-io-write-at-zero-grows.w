// corpus.md §5.K.26 A-io-write-at-zero-grows ✅ a zero-length `write_at` changes nothing, even past the end: a read after a zero-length write at 3 finds an empty file (value 0)

//~ OUTCOME value 0
fn main[sy: Sys]() -> Int {
    let empty: Array[0] u8 = array_repeat(0u8, 0);
    let dst: Array[4] u8 = array_repeat(0u8, 4);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    sys_run[sy](op_write_at(&fd, array_view(&empty), 3usize));
                    let r = sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize));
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
