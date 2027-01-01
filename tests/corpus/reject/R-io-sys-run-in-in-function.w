// corpus.md §5.R.6 R-io-sys-run-in-in-function ❌ R-Sys: `sys_run_in`'s table is `self.f` of the handler whose clause or `finally` it is written in: a function holds no handler state, so a cancel request could not reach its call through the table. Static only

//~ ERROR R-Sys @5
fn wait[sy: Sys](t: &Slots[Unit, once], l: &Fd) -> Int {
    match sys_run_in[sy](t, op_accept(l, 9223372036854775807)) {
        Some(r) => match r {
            Ok(c) => { sys_run[sy](op_close(c)); 1 },
            Err(e) => 0
        },
        None => 0
    }
}
fn main() -> Int { 0 }
