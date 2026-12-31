// corpus.md §5.K.33 A-io-file-limit-edges ✅ a `write_at` ending exactly at the 2^24-byte file limit grows the file, a zero-length one past it changes nothing, and a `read_at` ending exactly at `i64::MAX` reads nothing
// (kills `src/interp/device.rs:457:29: replace > with == in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:457:29: replace > with >= in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:457:25: replace + with * in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:457:14: replace > with == in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:457:14: replace > with >= in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:71:31: replace > with == in past_i64`, `src/interp/device.rs:71:31: replace > with >= in past_i64`) Two bytes at 2^24 - 2 end at the limit (not past it) and zero bytes at 2^24 + 1 write nothing, so neither ends the run (memory limit); one byte at `i64::MAX - 1` ends at `i64::MAX`, which `pread` allows (not `EINVAL`, 22). Value 2·10000 + 0·100 + 0.
//~ OUTCOME value 20000
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => { if n == 0usize { 0 } else { if n == 2usize { 2 } else { 9 } } }, Err(e) => e }
}
fn main[sy: Sys]() -> Int {
    let two: Array[2] u8 = array_repeat(0u8, 2);
    let empty: Array[0] u8 = array_repeat(0u8, 0);
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let a = sys_run[sy](op_write_at(&fd, array_view(&two), 16777214usize));
                    let b = sys_run[sy](op_write_at(&fd, array_view(&empty), 16777217usize));
                    let c = sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 9223372036854775806usize));
                    sys_run[sy](op_close(fd));
                    code(a) *% 10000 +% code(b) *% 100 +% code(c)
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
