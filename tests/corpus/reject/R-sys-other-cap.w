// corpus.md §5.R.6 R-sys-other-cap ❌ R-Sys: `sys_run` takes the root's `Sys` capability, not another effect's

//~ ERROR R-Sys @5
effect Other { tail op o() -> Int; }
fn g[o: Other]() -> Int { sys_run[o](op_listen(0x7f000001u32, 1u16, 1)); 1 }
fn main() -> Int { 1 }
