// Two steps. (1) docs/agent/rules.md rule 30, enforced at the build: an optimized build of this
// crate (`release`, `gate`, `measure`: every profile above opt-level 0) under
// `CARGO_INCREMENTAL=1` is refused. The variable overrides the profiles' `incremental = false`,
// and an incremental release build of this tree compiled `Checker::bound_misses` without one of
// its tests, so `weir check` rejected programs HEAD accepts (decision 3859). Cargo hands a build
// script its own environment and `OPT_LEVEL`, and reruns the script when the variable changes;
// scripts/rule30_test.sh shows the refusal. (2) `stdlib::module_of`'s table, std's top-level
// `pub` items by name, generated from std's text, which is constant per binary.

#[path = "src/stdlib/scan.rs"]
mod scan;
#[path = "src/sha256.rs"]
mod sha256;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CARGO_INCREMENTAL");
    let incremental = std::env::var("CARGO_INCREMENTAL").unwrap_or_default();
    let opt_level = std::env::var("OPT_LEVEL").unwrap_or_default();
    if incremental == "1" && opt_level != "0" {
        eprintln!(
            "an optimized build (opt-level {opt_level}) under CARGO_INCREMENTAL=1 miscompiles \
             the checker (decision 3859). Unset it or set CARGO_INCREMENTAL=0, then build again."
        );
        std::process::exit(1);
    }
    std_items(std_sources());
}

// An edit to the embedded sources invalidates the checked node annotations even before
// the std suite runs. Compute the key here rather than hashing all of std on each CLI run.
fn std_sources() -> Vec<(String, String)> {
    println!("cargo:rerun-if-changed=std");
    println!("cargo:rerun-if-changed=src/sha256.rs");
    let mut hash = sha256::Sha256::default();
    let mut add = |name: &str, bytes: &[u8]| {
        for part in [name.as_bytes(), bytes] {
            hash.update(&(part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    };
    for file in ["src/prelude.rs", "src/stdlib.rs"] {
        println!("cargo:rerun-if-changed={file}");
        add(file, &std::fs::read(file).expect("embedded sources"));
    }
    let mut paths = std::fs::read_dir("std")
        .expect("std/")
        .map(|e| e.expect("std file").path())
        .filter(|p| {
            matches!(
                p.extension().and_then(|s| s.to_str()),
                Some("weir" | "iface" | "pkg")
            )
        })
        .collect::<Vec<_>>();
    paths.sort();
    let mut modules = Vec::new();
    for p in paths {
        let name = p.file_name().unwrap().to_str().expect("a UTF-8 name");
        let text = std::fs::read_to_string(&p).expect("a std source");
        add(name, text.as_bytes());
        if let Some(module) = name.strip_suffix(".weir") {
            modules.push((module.to_owned(), text));
        }
    }
    println!("cargo:rustc-env=WEIR_STD_VERSION={}", hash.hex());
    modules
}

/// Writes `$OUT_DIR/std_items.rs`, `std_traits.rs` and `std_builtins.rs`: `scan::index` over
/// std's modules in file-name order, the order of `stdlib::FILES`, each a sorted
/// `&[(item, module)]` (`stdlib`'s tests check all three).
fn std_items(files: Vec<(String, String)>) {
    println!("cargo:rerun-if-changed=src/stdlib/scan.rs");
    let dir = std::env::var("OUT_DIR").expect("cargo sets OUT_DIR");
    for (file, which) in [
        ("std_items.rs", scan::Items::Any),
        ("std_traits.rs", scan::Items::Traits),
        ("std_builtins.rs", scan::Items::Builtins),
    ] {
        let index = scan::index(files.iter().map(|(m, t)| (m.as_str(), t.as_str())), which);
        let mut out = String::from("[\n");
        for (item, module) in index {
            out.push_str(&format!("    ({item:?}, {module:?}),\n"));
        }
        out.push(']');
        std::fs::write(format!("{dir}/{file}"), out).expect("OUT_DIR is writable");
    }
}
