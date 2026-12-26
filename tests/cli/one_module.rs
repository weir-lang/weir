//! `weir check --lib` and `weir interface --bless --lib` judge one module, its imports read by
//! their committed entries (surface.md §11 "One module").

use std::path::Path;

use super::{Scratch, weir_in, write_tree};

/// `geo/` with every `.iface` blessed: `area` calls `shape`, whose `const`s the test's sources
/// read, and `shape` calls `unit`.
fn geo() -> Scratch {
    let dir = Scratch::new("one-module");
    write_tree(
        dir.path(),
        &[
            ("weir.pkg", "package geo\n"),
            ("unit.weir", UNIT),
            ("shape.weir", SHAPE),
            ("area.weir", AREA),
            ("main.weir", MAIN),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    dir
}

const UNIT: &str = "pub fn twice(n: Int) -> Int {\n    n +% n\n}\n";
const SHAPE: &str = "use unit::{twice};\n\npub struct Side {\n    pub n: Int,\n}\n\n\
    pub const FOUR: Int = quad(1);\n\nconst _: Unit = whole();\n\n\
    pub fn quad(n: Int) -> Int {\n    twice(twice(n))\n}\n\nfn whole() -> Unit {}\n\n\
    pub fn side(n: Int) -> Side {\n    Side { n }\n}\n";
const AREA: &str = "use shape::{FOUR, Side, side};\n\n\
    pub fn area(s: &Side) -> Int {\n    s.n *% s.n +% FOUR\n}\n\n\
    pub fn unit_area() -> Int {\n    area(&side(1))\n}\n";
const MAIN: &str = "use area::{unit_area};\n\nfn main() -> Int {\n    unit_area()\n}\n";

fn check(dir: &Path, args: &[&str]) -> (i32, String) {
    let (code, out, err) = weir_in(dir, &[&["check", "--format", "short"], args].concat());
    (code, out + &err)
}

fn edit(dir: &Path, file: &str, from: &str, to: &str) {
    let text = std::fs::read_to_string(dir.join(file)).expect("read");
    assert!(text.contains(from), "{file}: {from}");
    std::fs::write(dir.join(file), text.replace(from, to)).expect("write");
}

/// A stale import is one report at the line that loads it, whatever it lacks: a file, entries
/// or an entry of the signature called. A function nothing calls lacks nothing.
#[test]
fn a_stale_import_is_one_report_where_it_is_loaded() {
    let dir = geo();
    let says = |file: &str, want: &str| {
        let (code, text) = check(dir.path(), &["--lib", file]);
        assert_eq!(code, 1, "{want}: {text}");
        assert_eq!(text.lines().count(), 1, "{want}: {text}");
        assert!(text.contains(want), "{want}: {text}");
    };
    edit(
        dir.path(),
        "shape.weir",
        "pub fn side(n: Int) -> Side {\n    Side { n }\n}\n",
        "pub fn side(b: Bool) -> Side {\n    Side { n: if b { 1 } else { 0 } }\n}\n\n\
         pub fn both(a: Int, b: Int) -> Side {\n    Side { n: a +% b }\n}\n",
    );
    edit(dir.path(), "area.weir", "side(1)", "side(true)");
    says(
        "area.weir",
        "area.weir:1:1: error[R-Interface]: `shape.iface`, which this check reads the module by, \
         has another signature of `side`; `weir interface --bless --lib shape.weir` rewrites it",
    );
    edit(dir.path(), "area.weir", "side}", "both}");
    edit(dir.path(), "area.weir", "side(true)", "both(1, 2)");
    says(
        "area.weir",
        "`shape.iface`, which this check reads the module by, has no entry for",
    );
    std::fs::remove_file(dir.join("shape.iface")).expect("remove");
    says(
        "area.weir",
        "`shape.iface`, which this check reads the module by, is missing;",
    );
    edit(dir.path(), "area.weir", "area(&both(1, 2))", "FOUR");
    edit(dir.path(), "area.weir", "FOUR, Side, both", "FOUR, Side");
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "--lib", "area.weir"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        check(dir.path(), &["--lib", "area.weir"]),
        (0, "ok\n".into())
    );
}
