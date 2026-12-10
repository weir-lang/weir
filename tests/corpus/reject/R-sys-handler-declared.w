// corpus.md §5.R.6 R-sys-handler-declared ❌ W-Root: `Sys` is the root's alone, so no handler may be declared for it, and `sys_run` never gets a capability from a handler

//~ ERROR W-Root @5
effect Dev { tail op nap(n: Int) -> Int; }
handler X for Sys {}
fn main() -> Int { 1 }
