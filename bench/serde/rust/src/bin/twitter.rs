// twitter: json-benchmark's `Twitter` against bench/serde/twitter.weir (`serde_bench::run`).
use serde_bench::twitter::Twitter;
use std::process::ExitCode;

fn main() -> ExitCode {
    serde_bench::run(|v: &Twitter| v.statuses.len() as i64)
}
