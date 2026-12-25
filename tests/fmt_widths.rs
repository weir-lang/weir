//! `weir fmt` changes the layout only, over every `.weir` file of the repository at three widths
//! (surface.md §14). Tier `check` (docs/process.md §8 item 3): it elaborates each file up to
//! seven times, minutes of CPU, so it is no `quick` suite and no mutation target.

mod common;

use std::path::Path;

use weir::package::FsLoader;

/// The widths every file is laid out at: `weir fmt`'s own, and two where nearly every list,
/// row, `&&`/`||` chain and block breaks (0 breaks every one that can).
const WIDTHS: &[usize] = &[100, 40, 0];

/// One module of selfhost/ in so many is elaborated, by its name, which a later one does not move.
const ELABORATED: u32 = 8;

fn sum(name: &str) -> u32 {
    name.bytes()
        .fold(7, |n, b| n.wrapping_mul(31).wrapping_add(b.into()))
}

/// Every `.weir` file of the repository that parses, laid out at each of `WIDTHS`, keeps its
/// tokens (trailing commas aside), its comments and its `weir elaborate` output, is that width's
/// fixed point, and formats back at 100 columns to a fixed point with the same meaning
/// (`common::fmt::relaid_breaks`). tests/fmt.rs holds the invariants at 100 columns, over the
/// surface corpus and `examples/` with the checker's verdict, and canonicity over the rest; a
/// form no file breaks at 100 columns went unchecked there: a parenthesised `fn` type broken
/// into a 1-tuple (selfhost.md gap 22, decision 8860). Of selfhost/, each of whose modules loads
/// hundreds of others, one in `ELABORATED` is elaborated.
#[test]
fn layout_only_at_every_width() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = common::fmt::repository_files(root);
    let results = common::par_map(&files, |p| {
        let name = p.strip_prefix(root).unwrap_or(p).display().to_string();
        let src = std::fs::read_to_string(p).expect("read program");
        let elaborates = !name.starts_with("selfhost/") || sum(&name).is_multiple_of(ELABORATED);
        common::fmt::relaid_breaks(&p.to_string_lossy(), &src, &FsLoader, WIDTHS, elaborates)
            .err()
            .map(|e| format!("FAIL {name}: {e}"))
    });
    println!("fmt widths: {} files at {WIDTHS:?}", files.len());
    let failures: Vec<String> = results.into_iter().flatten().collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
