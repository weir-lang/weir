// corpus.md §5.R.8 A-device-operand-literals ✅ R-IntLit clause 2: an unsuffixed literal for a device op's `usize` operand has that type, as for every other built-in's parameter
// The offset of the write and of the read is a `usize`; the flags and the mode are `Int`s.
//~ OUTCOME value 98
fn copied[s: Sys](f: &Fd) -> Int {
    let b = [0u8, 0u8];
    match sys_run[s](op_write_at(f, b"ab", 1)) { Ok(n) => (), Err(e) => return e };
    match sys_run[s](op_read_at(f, array_view_mut(&mut b), 2)) {
        Ok(n) => match byte_get(array_view(&b), 0) { Some(c) => from<u8, Int>(c), None => 0 },
        Err(e) => e
    }
}
fn main[s: Sys]() -> Int {
    match sys_run[s](op_cwd()) {
        Ok(d) => {
            let r = match sys_run[s](op_openat(&d, b"f", 7, 0o644)) {
                Ok(f) => { let n = copied[s](&f); sys_run[s](op_close(f)); n },
                Err(e) => e
            };
            sys_run[s](op_close(d));
            r
        },
        Err(e) => e
    }
}
