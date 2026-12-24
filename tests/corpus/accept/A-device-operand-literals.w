// corpus.md §5.R.8 A-device-operand-literals ✅ R-IntLit clause 2: an unsuffixed literal for a device op's `u16`, `u32` or `usize` operand has that type, as for every other built-in's parameter
// The address (127.0.0.1) is a `u32` and the port a `u16`; the backlog is an `Int`.
//~ OUTCOME value 98
fn listens[s: Sys]() -> Bool {
    match sys_run[s](op_listen(2130706433, 0, 4)) {
        Ok(f) => { sys_run[s](op_close(f)); true },
        Err(e) => false,
    }
}
fn main[s: Sys]() -> Int { if listens[s]() { 98 } else { 0 } }
