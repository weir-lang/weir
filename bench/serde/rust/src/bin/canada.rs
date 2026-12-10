// canada: json-benchmark's `Canada` against bench/serde/canada.weir (`serde_bench::run`).
use serde_bench::canada::Canada;
use std::process::ExitCode;

fn main() -> ExitCode {
    serde_bench::run(|v: &Canada| v.features.len() as i64)
}
