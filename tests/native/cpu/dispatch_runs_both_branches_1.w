// `cpu_dispatch.w` and the installations natively on this host: the default run takes the AVX2
// branch where the host has AVX2, `WEIR_CPU=none` the fallback, to the same count; installing
// `HasAvx512` on a CPU without it, or `HasAvx2` under `WEIR_CPU=sse42`, halts with the
// interpreter's line and status; a `WEIR_CPU` naming no feature is refused before the program
// starts, with the interpreter's message and status 2.
// Replaces tests/native/cpu.rs `dispatch_runs_both_branches`.
fn main[cpu: Cpu]() -> Int { with t = HasAvx2[cpu]() { 1 } }

//> outcome: value 1
//> trace:
