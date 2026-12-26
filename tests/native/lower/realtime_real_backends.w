// Systems.md §27.5:
// Replaces tests/native.rs `realtime_real_backends`.
fn main[sy: Sys]() -> Int { sys_run[sy](op_realtime()) }

//> outcome: value 1000000000000000000
//> trace:
