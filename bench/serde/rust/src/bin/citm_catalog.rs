// citm_catalog: json-benchmark's `CitmCatalog` against bench/serde/citm_catalog.weir (`serde_bench::run`).
use serde_bench::citm_catalog::CitmCatalog;
use std::process::ExitCode;

fn main() -> ExitCode {
    serde_bench::run(|v: &CitmCatalog| v.performances.len() as i64)
}
