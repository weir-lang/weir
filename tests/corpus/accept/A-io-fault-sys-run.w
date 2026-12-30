// corpus.md §5.K.26 A-io-fault-sys-run ✅ With one injected fault per path, a faulted `sys_run` write or read reports its errno's arm (100 or 200); `openat` and `close` never fault, so no path ends at the `openat` error arm

//~ IO-FAULTS 1
//~ OUTCOMES value 1 | value 100 | value 200
fn main[sy: Sys]() -> Int {
    let src: Array[1] u8 = array_repeat(0u8, 1);
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let c = match sys_run[sy](op_write_at(&fd, array_view(&src), 0usize)) { Ok(n) => 0, Err(e) => 100 };
                    let d = match sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize)) { Ok(n) => { if n == 1usize { 1 } else { 0 } }, Err(e) => 200 };
                    sys_run[sy](op_close(fd));
                    c +% d
                },
                Err(e) => 1000
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
