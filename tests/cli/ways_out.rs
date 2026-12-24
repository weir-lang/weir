//! Messages that name the form to write where a program writes one Weir has not, or two names meet:
//! what each surface case's error says, its rule and line being the case's own. A module of
//! tests/cli.rs.

use super::run;

/// `weir check` of surface case `case`, whose modules are not beside it here.
fn said(case: &str) -> String {
    let path = format!("{}/tests/surface/{case}.weir", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(&path).expect("read a case");
    let (_, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    format!("{out}{err}")
}

/// A log written by a task of `Evented`: `ToStderr` crosses its threads, `Filter` does not, and
/// no help edits std, whose text is not the program's (decision 16115), nor asks for `Net local`,
/// which `Evented` does not meet.
#[test]
fn no_help_edits_std() {
    let src = |inner: &str| {
        format!(
            "use std::log::{{Filter, Level, Log, ToStderr, info}};\nuse std::net::{{Addr, Evented, Listener, Net}};\n\nfn work() with Net, Log {{\n    info(\"a\");\n    if Listener::bind(Addr::loopback(80), 1) is Ok(_) {{ info(\"b\") }}\n}}\n\nfn main() with Reactor, Stderr, Alloc, Sys, Threads {{\n    with ToStderr(Level::Info);\n    {inner}with Evented(slots(), 1, atomic(false)) {{ work() }}\n}}\n"
        )
    };
    let check = |inner: &str| {
        let (code, out, err) = run("main.weir", &src(inner), &["check", "--format", "short"]);
        (code, format!("{out}{err}"))
    };
    let (code, said) = check("");
    assert!(code == 0 && !said.contains("error["), "{said}");
    let (code, said) = check("with Filter(Level::Info, \"\");\n    ");
    assert!(code == 1 && said.contains("error[R-Bound]"), "{said}");
    assert!(
        said.contains("declare it portable in the row")
            && !said.contains("Net local")
            && !said.contains("<std>/log.weir"),
        "{said}"
    );
}

/// `use m::{self}` is Rust's import of the module itself.
#[test]
fn a_module_is_imported_by_its_path() {
    let src = "use std::args::{self};\n\nfn main() {}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let said = format!("{out}{err}");
    assert!(
        code == 1 && said.contains("write `use std::args;`"),
        "{said}"
    );
}

#[test]
fn an_error_names_the_form_to_write() {
    for (case, wants) in [
        (
            "reject/R-held-inside-halting-panic",
            &[
                "install `PanicIsFatal` outside `Pool`",
                "declare `{panic: terminal}` for the `Panic` of the function whose task needs this",
            ][..],
        ),
        (
            "reject/S-parse-lifetime",
            &["Weir has no lifetime parameters, so drop it"],
        ),
        (
            "reject/S-parse-glob-import",
            &["there is no glob import: name the items"],
        ),
        (
            "reject/S-type-compare-literal-borrow",
            &[
                "a literal with a `&Int`: write `*` before the borrow",
                "a literal with a `&u8`",
            ],
        ),
        (
            "reject/S-type-closure-calls-callback",
            &[
                "cannot call `g`, a callback of the code around it",
                "from a `for` loop",
            ],
        ),
        (
            "reject/S-name-op-or-import",
            &[
                "both the function `std::bytes::find`",
                "an op of `Page`",
                "write `Page.find(…)`",
            ],
        ),
        (
            "accept/A-unused-handler-warns",
            &[
                "main.weir:31:10: warning[S-UnusedHandler]: nothing in this `with` performs `Refuse`",
                "main.weir:31:17: note: `f` performs where it was written",
            ],
        ),
        (
            "reject/R-canon-closure-callee-panic",
            &[
                "it needs `Panic.panic: terminal` of what an installation supplies",
                "does not satisfy `put`'s bound: it supplies `panic: raise`",
            ],
        ),
        (
            "reject/R-reflect-every-field",
            &[
                "field `a: A` of `P` has no canonical `Eq`; field `b: B`",
                "; field `d: Option<B>`",
            ],
        ),
        (
            "reject/S-name-closure-row-handler",
            &[
                "`Same` is a handler",
                "brace the body",
                "{ with Same { … } }",
            ],
        ),
        (
            "reject/S-type-closure-handler-state",
            &[
                "cannot name the `self` of a handler or a `drop` block",
                "let n = self.n;",
            ],
        ),
        (
            "reject/S-type-closure-drop-state",
            &["cannot name the `self` of a handler or a `drop` block"],
        ),
        (
            "reject/S-type-closure-param-called",
            &["type cannot be inferred; annotate"],
        ),
        (
            "reject/S-type-slice-elements-compared",
            &["which a slice has none of", "for x in a, y in b { … }"],
        ),
        (
            "reject/S-parse-destroy-element",
            &["never an element", "`v[i] = x`", "`v.remove(i)`"],
        ),
        (
            "reject/S-type-text-pattern-string",
            &["as_bytes()", "b\"…\""],
        ),
        (
            "reject/S-type-bool-bits-number",
            &["the left is `Bool`, the right `Int`"],
        ),
    ] {
        let got = said(case);
        for want in wants {
            assert!(got.contains(want), "{case}: no {want:?} in:\n{got}");
        }
    }
}

/// A type and a function another module declares and the file does not import: the module is
/// named, two modules when two declare one, and nothing follows from the unknown type.
#[test]
fn an_unimported_item_names_its_module() {
    let dir = super::Scratch::new("cli");
    let write = |name: &str, src: &str| std::fs::write(dir.join(name), src).expect("write");
    write(
        "a.weir",
        "pub struct Cap: copy { pub n: Int }\npub fn made() -> Int { 1 }\n",
    );
    write("c.weir", "pub fn made() -> Int { 2 }\n");
    write("b.weir", "use a;\npub struct Hold: copy { pub c: Cap }\n");
    write(
        "main.weir",
        "use a::{Cap};\nuse b::{Hold};\nuse c;\nfn main() -> Int {\n    let h = Hold { c: Cap { n: made() } };\n    h.c.n\n}\n",
    );
    let (code, out, err) = super::weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    let got = format!("{out}{err}");
    assert_eq!(got.matches("error[").count(), 2, "{got}");
    assert!(
        got.contains(
            "b.weir:2:32: error[S-Name]: unknown type `Cap`; it is `a::Cap`: add `use a::{Cap};`"
        ) && got.contains("unknown function `made`; import the one meant of `a::made`, `c::made`"),
        "{got}"
    );
}

/// In a package the `use` named is the one this file would write: after the package's own name,
/// or from the name its `dep` line gives the other package. It loads.
#[test]
fn a_packages_item_is_named_by_the_path_its_use_takes() {
    let dir = super::Scratch::new("cli");
    for d in ["app", "geo"] {
        std::fs::create_dir(dir.join(d)).expect("a directory");
    }
    let write = |name: &str, src: &str| std::fs::write(dir.join(name), src).expect("write");
    write("geo/weir.pkg", "package geo\n");
    write("geo/area.weir", "pub struct G: copy { pub x: Int }\n");
    write("app/weir.pkg", "package app\ndep gg path ../geo\n");
    write(
        "app/m.weir",
        "pub struct Cap: copy { pub n: Int }\npub enum Shape: copy { Dot, Line }\npub effect Loud { fn loud(); }\npub handler Quiet for Loud { fn loud() {} }\npub trait Tr { fn tr(&self) -> Int; }\n",
    );
    let body = "fn f() with Loud { loud() }\nfn g<T: Tr>(t: &T) -> Int { t.tr() }\nfn main() -> Int {\n    with Quiet { f() };\n    let c = Cap { n: 1 };\n    let _s = Shape::Dot;\n    c.n +% G { x: 1 }.x\n}\n";
    let run = |uses: &str| {
        write("app/main.weir", &format!("{uses}{body}"));
        let main = dir.join("app/main.weir");
        super::weir_in(
            dir.path(),
            &["check", "--format", "short", main.to_str().expect("a path")],
        )
    };
    let (code, out, err) = run("use m;\nuse gg::area;\n");
    assert_eq!(code, 1, "{out}{err}");
    let got = format!("{out}{err}");
    for want in [
        "unknown effect or limit `Loud`; it is `m::Loud`: add `use m::{Loud};`",
        "unknown trait `Tr`; it is `m::Tr`: add `use m::{Tr};`",
        "unknown handler `Quiet`; it is `m::Quiet`: add `use m::{Quiet};`",
        "it is `m::Cap`: add `use m::{Cap};`",
        "with `use m::{Shape};`",
        "it is `gg::area::G`: add `use gg::area::{G};`",
    ] {
        assert!(got.contains(want), "no {want:?} in:\n{got}");
    }
    let (_, out, err) = run("use m::{Loud, Tr, Quiet, Cap, Shape};\nuse gg::area::{G};\n");
    let got = format!("{out}{err}");
    assert!(!got.contains("error[S-"), "{got}");
}
