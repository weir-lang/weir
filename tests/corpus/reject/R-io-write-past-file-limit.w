// corpus.md §5.K.33 R-io-write-past-file-limit ❌ W-Type: an unrelated `let`; unchecked, a one-byte `write_at` at 2^24 grows the file past its limit and ends the run (memory limit)
// (kills `src/interp/device.rs:457:14: replace > with < in M<'a, 'p, 't>::write_at`, `src/interp/device.rs:457:14: replace > with == in M<'a, 'p, 't>::write_at`) A non-empty write ending past `MAX_FILE_BYTES` is the machine's limit, not the program's meaning (A-io-file-limit-edges has the writes that stay within it); the mutants let it grow the file and the run ends in an outcome.
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive memory
fn main[sy: Sys]() -> Int {
    let one: Array[1] u8 = array_repeat(0u8, 1);
    let bad: Bool = 1;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let r = sys_run[sy](op_write_at(&fd, array_view(&one), 16777216usize));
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
