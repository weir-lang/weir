// corpus.md §5.K.192 A-io-fault-sys-run-errno ✅ R-Device: A-io-fault-sys-run with each error arm answering its errno: an injected fault fails a file access with `EIO` (5)
// Decision 1920's survivors `fault_errno` → 0, 1, -1: the faulted paths of A-io-fault-sys-run land in the error arm whatever the errno; here a faulted `write_at` answers 5 * 100 (the read then counts 0) and a faulted `read_at` 5 * 10000, beside the clean path's 1.
//~ IO-FAULTS 1
//~ OUTCOMES value 1 | value 500 | value 50000
fn main[sy: Sys]() -> Int {
    let src: Array[1] u8 = array_repeat(0u8, 1);
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let c = match sys_run[sy](op_write_at(&fd, array_view(&src), 0usize)) { Ok(n) => 0, Err(e) => e *% 100 };
                    let d = match sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize)) { Ok(n) => { if n == 1usize { 1 } else { 0 } }, Err(e) => e *% 10000 };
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
