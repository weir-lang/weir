//! `weir build --manifest` (systems.md §26.7): the assumption ledger of one build, written beside
//! the binary. It states what the program's safety rests on beyond the checker, from what this
//! build computed: the root authority `main` takes and the device classes its lowered ops add up
//! to, the trusted code reached from `main` (`unsafe` blocks, linked externs, foreign effects'
//! `link` handlers, externs' declared rows), and how the binary was built [from seL4's and
//! CakeML's stated trusted bases, and the per-image ledger of Graydon Hoare's Millipede]. A fact
//! the build does not compute is named under `not computed here`, never guessed.
//!
//! Line-oriented and ordered, so two builds' manifests diff line by line: a section header at
//! column 0, then `  <key> <value>` lines, one per entry, `none` for a key with no entry.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::check::Index;
use crate::prelude::Feature as CpuFeature;
use crate::sha256::Sha256;
use crate::syntax::{Block, ExprKind, FileId, FnDecl, SourceMap, Span};

use super::{BuildOpts, Built, ClaimMode, DebugInfo};

/// The source items a lowered program instantiates, by name (`lower::reached_items`): its
/// functions, handlers (a clause, `finally` or backing of an instance), types with drop glue,
/// and externs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reached {
    pub fns: BTreeSet<String>,
    pub handlers: BTreeSet<String>,
    pub types: BTreeSet<String>,
    pub externs: BTreeSet<String>,
}

/// Whose a source file is: the entry package's (or, for an entry in no package, a file in none
/// either), a dependency's, or the library's (std or the prelude, `Program::library`), whose
/// text the compiler's version fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    Program,
    Dependency,
    Std,
}

/// What the manifest says of the program beyond its index: its entry file, its package, the
/// compiler's version, and whose each file is.
pub struct About<'a> {
    pub sources: &'a SourceMap,
    pub entry: FileId,
    pub package: Option<&'a str>,
    pub weir: &'a str,
    pub origin: &'a dyn Fn(FileId) -> Origin,
}

/// The fixed account of what is checked and by what (docs/guarantees.md).
const CHECKED: &[&str] = &[
    "verdict `weir check` accepted the program: its elaborated Core W satisfies every rule of docs/core.md §3",
    "backend the native code's only evidence is the differential of the interpreter against native binaries (tests/native.rs); no proof covers lowering, LLVM or clang",
    "guarantees what each guarantee rests on, proved, model-diffed, monitored or rules only: docs/guarantees.md",
];

/// What this build does not compute, and how to ask.
const NOT_COMPUTED: &[&str] = &[
    "certified whether the program is inside the Lean model's certified fragment: `just certify <file>`",
    "paths the directories a held `files` class reaches are the working directory, the `--dir` preopens and the directories of the paths its arguments name, known only then",
];

/// The manifest of `prog` built with `opts` into `built`.
pub fn text(prog: &Index<'_>, about: &About<'_>, opts: BuildOpts<'_>, built: &Built) -> String {
    let sm = about.sources;
    let mut out = String::from("weir build manifest\nprogram\n");
    let line = |out: &mut String, key: &str, value: &str| {
        let _ = writeln!(out, "  {key} {value}");
    };
    line(&mut out, "entry", sm.name(about.entry));
    line(&mut out, "package", about.package.unwrap_or("none"));
    line(&mut out, "compiler", about.weir);
    for file in sm.files().filter(|&f| (about.origin)(f) != Origin::Std) {
        let mut h = Sha256::default();
        h.update(sm.text(file).unwrap_or_default().as_bytes());
        line(
            &mut out,
            "source",
            &format!("{} sha256 {}", sm.name(file), h.hex()),
        );
    }
    line(&mut out, "profile", opts.opt.flag());
    let debug = match opts.debug {
        DebugInfo::None => "none",
        DebugInfo::LineTables => "line tables (-g)",
    };
    line(&mut out, "debug-info", debug);
    let sanitizer = opts.sanitizer.map_or("none", |_| "thread (--tsan)");
    line(&mut out, "sanitizer", sanitizer);
    let claims = match opts.claims {
        ClaimMode::Stated => "stated",
        ClaimMode::Assumed => "assumed (--assume-claims)",
        ClaimMode::Checked => "checked (--check-claims)",
    };
    line(&mut out, "claims", claims);
    line(
        &mut out,
        "cpu",
        opts.target.cpu.unwrap_or("clang's default"),
    );
    let features: Vec<String> = (opts.target.features.iter())
        .map(|f| format!("{}{}", if f.on { '+' } else { '-' }, f.name))
        .collect();
    line(&mut out, "target-features", &listed(&features, ","));
    let bits = built.isa.cpu_features();
    let assumed: Vec<&str> = (CpuFeature::ALL.into_iter())
        .filter(|f| bits & f.bit() != 0)
        .map(CpuFeature::op)
        .collect();
    line(&mut out, "cpu-features-assumed", &listed(&assumed, ", "));
    line(&mut out, "link-libs", &listed(opts.libs, ", "));

    out.push_str("root authority\n");
    let roots: Vec<&FnDecl> = match opts.library {
        Some(_) => (prog.program().fns.iter())
            .filter(|f| f.export.is_some())
            .collect(),
        None => vec![prog.fn_decl("main").expect("a built program has `main`")],
    };
    if let Some(lib) = opts.library {
        line(
            &mut out,
            "library",
            &format!("{} {}", lib.kind.name(), lib.name),
        );
    }
    for f in &roots {
        let takes: Vec<String> = (f.caps.iter())
            .map(|c| match &c.region {
                Some(r) => format!("{}[{r}]", shown(sm, &c.effect)),
                None => shown(sm, &c.effect).to_string(),
            })
            .collect();
        let takes = listed(&takes, ", ");
        match &f.export {
            Some(sym) if opts.library.is_some() => {
                line(&mut out, "export", &format!("{sym} takes {takes}"));
            }
            _ => line(&mut out, "main-takes", &takes),
        }
    }
    let classes = [
        (built.authority.net, "network"),
        (built.authority.files, "files"),
    ];
    let held: Vec<&str> = (classes.iter())
        .filter_map(|&(on, c)| on.then_some(c))
        .collect();
    line(&mut out, "device-classes", &listed(&held, ", "));
    let enforced = match opts.confine {
        true => "yes (--confine: seccomp, Landlock)",
        false => "no: listed only (--confine has the kernel enforce it)",
    };
    line(&mut out, "enforced", enforced);

    let from = if opts.library.is_some() {
        "the exports"
    } else {
        "main"
    };
    let _ = writeln!(out, "trusted code reached from {from}");
    let reached = &built.reached;
    let mut unsafes: BTreeMap<(Origin, &str), usize> = BTreeMap::new();
    let mut count = |b: &Block| {
        crate::check::walk_block(b, &mut |e| {
            if let ExprKind::Unsafe(_) = e.kind {
                let file = sm.range(e.span).0;
                *unsafes
                    .entry(((about.origin)(file), sm.name(file)))
                    .or_default() += 1;
            }
        })
    };
    for f in (prog.program().fns.iter()).filter(|f| reached.fns.contains(&f.name)) {
        count(&f.body);
    }
    for h in (prog.program().handlers.iter()).filter(|h| reached.handlers.contains(&h.name)) {
        for b in (h.clauses.iter().map(|c| &c.body)).chain(h.finally.as_ref()) {
            count(b);
        }
    }
    for s in (prog.program().structs.iter()).filter(|s| reached.types.contains(&s.name)) {
        if let Some(d) = &s.drop {
            count(&d.body);
        }
    }
    for (origin, key) in [
        (Origin::Program, "unsafe-program"),
        (Origin::Dependency, "unsafe-dependency"),
        (Origin::Std, "unsafe-std"),
    ] {
        let files: Vec<String> = (unsafes.iter())
            .filter(|((o, _), _)| *o == origin)
            .map(|((_, file), n)| format!("{file} {n}"))
            .collect();
        entries(&mut out, key, &files);
    }
    let externs = (prog.program().externs.iter()).filter(|x| reached.externs.contains(&x.name));
    let row = |r: &Option<Vec<String>>| match r {
        Some(atoms) => format!("with {{{}}}", atoms.join(", ")),
        None => "with *".to_string(),
    };
    let linked: Vec<String> = (externs.clone())
        .filter_map(|x| {
            let sym = x.symbol()?;
            let (name, at) = (shown(sm, &x.name), site(sm, x.span));
            Some(format!("{name} link \"{sym}\" {} at {at}", row(&x.row)))
        })
        .collect();
    entries(&mut out, "linked-extern", &linked);
    let foreign: Vec<String> = (roots.iter().flat_map(|f| &f.caps))
        .filter_map(|c| {
            let h = prog.foreign_handler(&c.effect, crate::syntax::Foreign::Link)?;
            let (effect, name) = (shown(sm, &c.effect), shown(sm, &h.name));
            Some(format!(
                "{effect} link handler {name} at {}",
                site(sm, h.span)
            ))
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    entries(&mut out, "foreign-effect", &foreign);
    let rows: Vec<String> = externs
        .filter(|x| x.link.is_none() && x.row.is_some())
        .map(|x| {
            let (name, at) = (shown(sm, &x.name), site(sm, x.span));
            format!("{name} {} at {at}", row(&x.row))
        })
        .collect();
    entries(&mut out, "extern-row", &rows);

    out.push_str("checked\n");
    for l in CHECKED {
        let _ = writeln!(out, "  {l}");
    }
    out.push_str("not computed here\n");
    for l in NOT_COMPUTED {
        let _ = writeln!(out, "  {l}");
    }
    out
}

/// `items` joined by `sep`, or `none`.
fn listed<S: AsRef<str>>(items: &[S], sep: &str) -> String {
    match items.is_empty() {
        true => "none".to_string(),
        false => (items.iter().map(AsRef::as_ref))
            .collect::<Vec<_>>()
            .join(sep),
    }
}

/// One `key value` line per entry of `values`, or `key none`.
fn entries(out: &mut String, key: &str, values: &[String]) {
    if values.is_empty() {
        let _ = writeln!(out, "  {key} none");
    }
    for v in values {
        let _ = writeln!(out, "  {key} {v}");
    }
}

/// An item's name as its program writes it: a surface path for an elaborated item.
fn shown<'s>(sm: &'s SourceMap, core: &'s str) -> &'s str {
    sm.surface_name(core).unwrap_or(core)
}

/// `file:line` of `span`.
fn site(sm: &SourceMap, span: Span) -> String {
    let (file, at, _) = sm.range(span);
    format!("{}:{}", sm.name(file), at.line)
}
