// corpus.md §5.R.6 R-sys-realtime ❌ R-BoundSupply: `sys_run` blocks the calling strand, and `realtime` excludes the root `Sys` row `{io, block}`, held where `main` supplies it (declaring `Sys` alone is admitted: `realtime`'s names are open)

//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
fn g[s: Sys](n: Int) -> Int within realtime {
    match sys_run[s](op_listen(0x7f000001u32, 7000u16, n)) { Ok(fd) => { sys_run[s](op_close(fd)); n }, Err(e) => e }
}
fn main[sy: Sys]() -> Int { g[sy](1) }
