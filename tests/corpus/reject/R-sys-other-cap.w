// corpus.md §5.R.6 R-sys-other-cap ❌ R-Sys: `sys_run` takes the root's `Sys` capability, not another effect's

//~ ERROR R-Sys @5
effect Other { tail op o() -> Int; }
fn g[o: Other]() -> Int { sys_run[o](op_listen(b"\x04\x00\x01\x00\x7f\x00\x00\x01", 1, 0)); 1 }
fn main() -> Int { 1 }
