// corpus.md §5.K.42 A-io-write-at-zero-edges ✅ a `write_at` inside a file keeps its length, and a zero-length `write_at` at exactly `i64::MAX` succeeds and writes nothing
// (kills `src/interp/device.rs:93:12: replace > with >= in positional_err`, `src/interp/device.rs:517:26: replace > with >= in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:527:22: replace > with >= in M<'a, 'p, 't>::write_at`) Decisions 560 and 569: one byte written at 0 of a 4-byte file leaves 4 bytes to read back (the mutant resizes it to 1); an offset of `i64::MAX` is no `EINVAL` for `pwrite` (only past it), and a zero-length write grows nothing, so it neither pays fuel for 2^63 bytes of zeros (inconclusive under the mutant) nor fails. Value 4·100 + 0.
//~ OUTCOME value 400
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn main[sy: Sys]() -> Int {
    let four: Array[4] u8 = array_repeat(0u8, 4);
    let one: Array[1] u8 = array_repeat(0u8, 1);
    let empty: Array[0] u8 = array_repeat(0u8, 0);
    let back: Array[4] u8 = array_repeat(0u8, 4);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let a = sys_run[sy](op_write_at(&fd, array_view(&four), 0usize));
                    let b = sys_run[sy](op_write_at(&fd, array_view(&one), 0usize));
                    let c = sys_run[sy](op_read_at(&fd, array_view_mut(&mut back), 0usize));
                    let d = sys_run[sy](op_write_at(&fd, array_view(&empty), 9223372036854775807usize));
                    sys_run[sy](op_close(fd));
                    code(c) *% 100 +% code(d)
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
