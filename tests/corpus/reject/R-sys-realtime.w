// corpus.md §5.R.6 R-sys-realtime ❌ R-BoundSupply: `sys_run` blocks the calling strand, and `realtime` excludes the root `Sys` row `{io, block}`, held where `main` supplies it (declaring `Sys` alone is admitted: `realtime`'s names are open)

//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
fn g[s: Sys](n: Int) -> Int within realtime {
    match sys_run[s](op_listen(b"\x04\x00\x58\x1b\x7f\x00\x00\x01", n, 0)) { Ok(fd) => { sys_run[s](op_close(fd)); n }, Err(e) => e }
}
fn main[sy: Sys]() -> Int { g[sy](1) }
