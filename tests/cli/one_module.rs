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

/// An error in an import's body is its own check's and the program's, not its importer's; one
/// in the module checked is reported as the program's check reports it.
#[test]
fn an_import_answers_for_its_own_body() {
    let dir = geo();
    assert_eq!(
        check(dir.path(), &["--lib", "area.weir"]),
        (0, "ok\n".into())
    );
    edit(dir.path(), "shape.weir", "Side { n }", "Side { n: true }");
    assert_eq!(
        check(dir.path(), &["--lib", "area.weir"]),
        (0, "ok\n".into())
    );
    for args in [&["--lib", "shape.weir"][..], &["main.weir"]] {
        let (code, text) = check(dir.path(), args);
        assert_eq!(code, 1, "{text}");
        assert!(text.contains("shape.weir:18:"), "{args:?}: {text}");
    }
    edit(dir.path(), "shape.weir", "Side { n: true }", "Side { n }");
    edit(
        dir.path(),
        "area.weir",
        "area(&side(1))",
        "area(&side(true))",
    );
    let alone = check(dir.path(), &["--lib", "area.weir"]);
    assert_eq!(alone, check(dir.path(), &["main.weir"]));
    assert_eq!(alone.0, 1, "{}", alone.1);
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

/// `--bless --lib` writes the module's own `.iface`, the bytes `--bless` writes, and nothing
/// else; a stale import refuses it, writing nothing.
#[test]
fn one_module_is_blessed_alone() {
    let dir = geo();
    let read = |f: &str| std::fs::read_to_string(dir.join(f)).expect("read");
    let bless = |args: &[&str]| weir_in(dir.path(), &[&["interface", "--bless"], args].concat());
    let was = read("area.iface");
    std::fs::remove_file(dir.join("area.iface")).expect("remove");
    let (code, out, err) = bless(&["--lib", "area.weir"]);
    assert_eq!((code, out.as_str()), (0, "wrote area.iface\n"), "{err}");
    assert_eq!(read("area.iface"), was);

    edit(
        dir.path(),
        "unit.weir",
        "n +% n",
        "if n < 0 { loop {} } else { n +% n }",
    );
    let (code, out, err) = bless(&["--lib", "shape.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "shape.iface is current\n"),
        "{err}"
    );
    let (code, out, _) = bless(&["--lib", "unit.weir"]);
    assert_eq!((code, out.as_str()), (0, "wrote unit.iface\n"));
    let (code, out, _) = bless(&["--lib", "shape.weir"]);
    assert_eq!((code, out.as_str()), (0, "wrote shape.iface\n"));
    let alone = read("shape.iface");
    assert!(alone.contains("may diverge"), "{alone}");
    let (code, _, err) = bless(&["main.weir"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(read("shape.iface"), alone);

    std::fs::remove_file(dir.join("shape.iface")).expect("remove");
    let (code, out, err) = bless(&["--lib", "area.weir"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("`weir interface --bless --lib shape.weir`"),
        "{err}"
    );

    let (code, _, err) = weir_in(dir.path(), &["interface", "--lib", "area.weir"]);
    assert_eq!(code, 2);
    assert!(err.contains("`--lib` goes with `--bless`"), "{err}");
}

/// Modules on a circle of imports with stale entries are blessed by one command, each with the
/// others it needs: neither could be first. The bytes are `--bless`'s, a module of the circle
/// whose entries serve is left alone, and one outside it still refuses.
#[test]
fn a_stale_circle_is_blessed_at_once() {
    let dir = Scratch::new("module-circle");
    let is = |me: &str, next: &str| {
        format!(
            "use {next}::{{{next}}};\n\npub fn {me}(n: Int) -> Int {{\n    if n < 1 {{ 0 }} else {{ {next}(n -% 1) }}\n}}\n"
        )
    };
    let even = is("even", "odd") + "\npub fn zero() -> Int {\n    base()\n}\n";
    let even = even.replace("use odd::{odd};", "use base::{base};\nuse odd::{odd};");
    write_tree(
        dir.path(),
        &[
            ("weir.pkg", "package ring\n"),
            ("base.weir", "pub fn base() -> Int {\n    0\n}\n"),
            ("even.weir", &even),
            ("odd.weir", &is("odd", "third")),
            ("third.weir", &is("third", "even")),
        ],
    );
    let bless = |args: &[&str]| {
        let (code, out, err) = weir_in(dir.path(), &[&["interface", "--bless"], args].concat());
        (code, out + &err)
    };
    let files = ["base.iface", "even.iface", "odd.iface", "third.iface"];
    let read = || files.map(|f| std::fs::read_to_string(dir.join(f)).unwrap_or_default());
    assert_eq!(bless(&["even.weir"]).0, 0);
    let whole = read();
    assert!(whole[1].contains("may diverge"), "{}", whole[1]);

    for f in &files[1..] {
        std::fs::remove_file(dir.join(f)).expect("remove");
    }
    let (code, text) = bless(&["--lib", "odd.weir"]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(read(), whole, "{text}");

    std::fs::remove_file(dir.join("odd.iface")).expect("remove");
    let (code, text) = bless(&["--lib", "even.weir"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("third.iface"), "{text}");
    assert_eq!(read(), whole, "{text}");

    std::fs::remove_file(dir.join("base.iface")).expect("remove");
    let (code, text) = bless(&["--lib", "even.weir"]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("`weir interface --bless --lib base.weir`"),
        "{text}"
    );
}
