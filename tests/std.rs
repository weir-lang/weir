//! The standard library (decision 825, research/stdlib.md §2.5): every file of `std/` is in the
//! table the binary embeds (`weir::stdlib::FILES`), checks as a library against its committed
//! `.iface`, which is exactly what `weir interface --bless` writes, and elaborates whole from a
//! Core W file's `use` line (that it and `tests/std/` are `weir fmt`-canonical is tests/fmt.rs's
//! `weir_files_are_canonical`); each module, `pub` item, `pub` method, op
//! and trait method has a doc comment (surface.md §15); each program in `tests/std/`, outside
//! every package, `use`s the embedded std, is accepted with std read as headers (what `weir
//! check` reads), prints the `//> ` lines that close it, and runs only where its check ran code
//! (`weir::conform`); and each doc test of std (a ` ```weir ` block of a doc comment) passes as
//! `weir test` judges one (`weir::cli::testing::judge`). Tier: quick.
//!
//! A case-per-worker harness (`common::run_cases`, as tests/corpus.rs): one case per module or
//! program and check, `std/<m>.weir (interface)`, `(library)`, `std/<m>.weir:<line> (doc)` for
//! the doc test whose fence is at that line, `tests/std/<p>.weir (conform)`,
//! `(footer)`, a searched-world program's `(history)`, a timed-wait program's `(outcomes)`, and
//! each check over the whole by its name (`std_items_have_doc_comments`); `--list`, `--exact`
//! and `--fail-fast` as libtest's.
//!
//! Sizing a program: the suite runs each program, and each of its `#[test]`s, with
//! `Limits::DEFAULT`'s one million interpreter steps (so do tests/native.rs's differentials), a
//! hundred times fewer than `weir run`'s default: `weir run --max-fuel 1000000` and `weir test
//! --max-fuel 1000000` reproduce the limit (bisect `--max-fuel`; `--trace-steps` lines are not
//! steps). Split a long check into `#[test]`s, and give its full-size run to a tests/native.rs
//! test that builds it with -O2: `btree_long_native` runs programs that take their size from an
//! argument with `full`, `calendar_full_range_native` and `num_exhaustive_native` swap
//! another function in as `main`. Footers compare after trimming each line's trailing spaces,
//! so a padded value is printed between brackets (`[{x:>4}]`); `weir fmt` drops the space after
//! `//> trace:`. A `net*` or `sim_net*` program that opens a socket names its port as `const
//! NAME: u16 = <port>;`, which tests/native.rs `std_net_programs_real_backends` replaces by a
//! port it holds; a port written inline fails there. `weir run`'s environment is the process's,
//! so a program reading a variable names one no host sets, or installs its own `Env` handler.
//! A program's name prefix says where else it runs: each `sim*` program explores to one path
//! (`world_programs_explore_one_outcome`), each `pool*` runs on threads and on both real backends
//! (tests/native.rs `std_pool_programs_threaded`) and each `net*` or `sim_net*` on both real
//! backends (`std_net_programs_real_backends`), each against its footer, so a program whose
//! outcome depends on the path takes a name outside them.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use common::incremental::{Shown, same};
use common::{OutputWithin, Scratch};
use weir::Analysis;
use weir::cli::testing::{self, Placement};
use weir::coins::Space;
use weir::conform::Walk;
use weir::diagnostics::Layout;
use weir::doc::{self, doctest::DocTest, doctest::footer, doctest::same_output};
use weir::exit::Exit;
use weir::interp::{self, ExploreBudget, Limits};
use weir::package::{FsLoader, Packages};
use weir::por::Reduction;
use weir::surface::{LoadOptions, StdLoad};
use weir::syntax::{AddrField, StatField};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// Every file under `dir`, by its path from `dir`, sorted.
fn tree(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).expect("read std dir") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                todo.push(p);
            } else {
                out.push(p.strip_prefix(dir).expect("under dir").to_path_buf());
            }
        }
    }
    out.sort();
    out
}

/// The `.weir` modules of `std/`, by their path from the repository root.
fn modules() -> Vec<String> {
    let modules: Vec<String> = (tree(&Path::new(ROOT).join("std")).into_iter())
        .filter(|p| p.extension().is_some_and(|x| x == "weir"))
        .map(|p| Path::new("std").join(p).display().to_string())
        .collect();
    assert!(!modules.is_empty(), "no modules in std/");
    modules
}

/// `weir args…` in `cwd`: exit code, stdout and stderr together.
fn weir_in(cwd: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(cwd)
        .args(args)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    let text = String::from_utf8(out.stdout).expect("utf-8 stdout")
        + &String::from_utf8(out.stderr).expect("utf-8 stderr");
    (out.status.code().expect("exit code"), text)
}

/// The reference `weir doc --std` writes documents every module and every `pub` item of std:
/// each has a doc comment (surface.md §15), whose first paragraph is its summary, and every link
/// one writes (``[`Buf`]``, `[std::task::Pool]`) names a documented item.
fn std_items_have_doc_comments() {
    use weir::doc::{Target, broken_links, load, reference};
    let (an, files) = match load(&Target::Std, &FsLoader, Layout::Human) {
        Ok(loaded) => loaded,
        Err(_) => panic!("std does not elaborate"),
    };
    let Ok(r) = reference(&an, &Target::Std, &files, Layout::Human) else {
        panic!("std has no reference");
    };
    assert_eq!(
        r.modules.len(),
        modules().len(),
        "a module of std is missing"
    );
    let missing = r.undocumented();
    assert!(
        missing.is_empty(),
        "{} std items have no doc comment (`///` before the item, `//!` atop the module):\n{}",
        missing.len(),
        missing.join("\n")
    );
    let broken = broken_links(&r);
    assert!(
        broken.is_empty(),
        "{} std doc links name nothing documented (a prelude name is written `Alloc`, not [`Alloc`]):\n{}",
        broken.len(),
        broken.join("\n")
    );
}

/// The search index of std's reference (`search-index.js`) points every item at an id its page
/// has, and gives a method its receiver with the impl's type arguments, its result and its row,
/// and a handler the effect it handles: what `search.js`'s name, type and effect queries read.
fn std_search_index_lands_on_its_pages() {
    use weir::doc::{Target, html, load, reference};
    use weir::json::Json;
    let Ok((an, files)) = load(&Target::Std, &FsLoader, Layout::Human) else {
        panic!("std does not elaborate");
    };
    let Ok(r) = reference(&an, &Target::Std, &files, Layout::Human) else {
        panic!("std has no reference");
    };
    let pages: BTreeMap<String, String> = html::pages(&r).into_iter().collect();
    let script = &pages["search-index.js"];
    let json = (script.strip_prefix("self.weirSearchIndex = "))
        .and_then(|s| s.strip_suffix(";\n"))
        .expect("the index sets self.weirSearchIndex");
    let ix = Json::parse(json).expect("the index is JSON");
    let arr = |j: &Json| j.as_arr().expect("an array").to_vec();
    let modules = arr(ix.get("modules").expect("modules"));
    let kinds = arr(ix.get("kinds").expect("kinds"));
    let items = arr(ix.get("items").expect("items"));
    assert!(items.len() > 1000, "{} items", items.len());
    let str_at = |j: &Json, i: usize| arr(j)[i].as_str().expect("a string").to_string();
    let int_at = |j: &Json, i: usize| arr(j)[i].as_i64().expect("an integer");
    let mut sigs = BTreeMap::new();
    for it in &items {
        let page = str_at(&modules[int_at(it, 2) as usize], 1);
        let anchor = str_at(it, 4);
        assert!(
            pages[&page].contains(&format!("id=\"{anchor}\"")),
            "{page} has no id {anchor}"
        );
        let kind = kinds[int_at(it, 0) as usize].as_str().expect("a kind");
        sigs.insert(format!("{kind} {anchor}"), arr(it)[7].to_string());
    }
    assert_eq!(
        sigs["method method.HashMap.insert"],
        r#"[[["HashMap","_","_"],["_"],["_"]],["Option","_"],["Alloc"],""]"#
    );
    assert_eq!(
        sigs["handler handler.FixedBuffer"],
        r#"[[["u8"],["usize"]],[],["Process"],"Alloc"]"#
    );
    assert_eq!(sigs["op op.Tasks.waker"], r#"[[],["Waker"],["Tasks"],""]"#);
}

/// The self-hosted weir's list of std's modules is std's modules, each once and in order: one that is
/// missing there is a module it cannot name.
fn self_hosted_modules_are_std_s() {
    let path = Path::new(ROOT).join("selfhost/elab/load.weir");
    let text = std::fs::read_to_string(path).expect("read selfhost/elab/load.weir");
    let list = text
        .split_once("pub const MODULES: [Str; ")
        .expect("MODULES")
        .1;
    let list = list.split_once("] = [").expect("its elements").1;
    let listed: Vec<&str> = (list.split_once("];").expect("its end").0)
        .split('"')
        .skip(1)
        .step_by(2)
        .collect();
    let mut std: Vec<String> = (modules().iter())
        .map(|m| {
            m.trim_start_matches("std/")
                .trim_end_matches(".weir")
                .to_string()
        })
        .collect();
    std.sort();
    assert_eq!(listed, std, "`MODULES` in selfhost/elab/load.weir");
}

/// The embedded table lists each file of `std/` once, with its text, and nothing else.
fn table_lists_every_std_file() {
    let dir = Path::new(ROOT).join("std");
    let on_disk: BTreeMap<String, String> = (tree(&dir).into_iter())
        .map(|p| {
            let text = std::fs::read_to_string(dir.join(&p)).expect("read std file");
            (p.display().to_string(), text)
        })
        .collect();
    let mut table = BTreeMap::new();
    for (name, text) in weir::stdlib::FILES {
        assert!(
            table.insert(name.to_string(), text.to_string()).is_none(),
            "`{name}` is listed twice in src/stdlib.rs"
        );
    }
    let missing: Vec<&String> = on_disk.keys().filter(|k| !table.contains_key(*k)).collect();
    let stale: Vec<&String> = table.keys().filter(|k| !on_disk.contains_key(*k)).collect();
    assert!(
        missing.is_empty() && stale.is_empty(),
        "src/stdlib.rs `FILES`: std/ files not listed {missing:?}, listed but not in std/ {stale:?}"
    );
    assert_eq!(on_disk, table, "an embedded std file differs from std/");
}

/// Each std module checks as a library (`weir check --lib`), its committed `.iface` included
/// (R-Interface). That std is canonically formatted is tests/fmt.rs `weir_files_are_canonical`.
fn checks_as_a_library(m: &str) -> Result<(), String> {
    let (code, text) = weir_in(Path::new(ROOT), &["check", "--lib", m]);
    match (code, text.as_str()) {
        (0, "ok\n") => Ok(()),
        _ => Err(format!("weir check --lib {m}: exit {code}\n{text}")),
    }
}

/// Each std module elaborates with every body (as `weir run` loads it) from a Core W file's
/// `use` line, which loads only what its module's `use` lines reach, so each std module names
/// every std module its bodies need, the implicit ones a surface entry loads included
/// (decisions 6570, 6791: `.is_ok()` in `std::lockfree` was S-Name from a `.w`). Each std item
/// it loads elaborates as it does in a surface program, which loads the implicit modules: a
/// method of `Option` resolved where `std::option` is not loaded can find another (`.take()`
/// found `Iterator::take` in `std::task`). And a surface program naming nothing else loads it
/// with its lazy lines left as no name of the program reaches them (surface.md §11), so no std
/// item calls one of the items or gated impls they drop, each item left elaborating as it does
/// with the whole of std.
fn std_modules_load_from_core_w() {
    let items = |an: &Analysis| -> BTreeMap<String, String> {
        let prog = an.program().expect("elaborated");
        (prog.items())
            .filter(|i| prog.std_files.contains(&i.span().file))
            .filter_map(|i| Some((i.name()?.to_string(), weir::print::item_text(i))))
            .collect()
    };
    let fails: Vec<String> = common::par_map(&modules(), |m| {
        let module = m.trim_end_matches(".weir").replace('/', "::");
        let src = format!("use {module}::{{}};\nfn main() -> Int {{ 0 }}\n");
        let an = Analysis::load("tests/std/probe.w", &src, &FsLoader, Default::default());
        if let Err(e) = an.program() {
            return Some(format!("use {module}: {}", an.sources().show(e)));
        }
        let lazy = Analysis::load("tests/std/probe.weir", &src, &FsLoader, Default::default());
        if let Err(e) = lazy.program() {
            return Some(format!("use {module} (lazy): {}", lazy.sources().show(e)));
        }
        // Every prelude-type module and std line, as a `.w`'s `use` lines load them.
        let whole = LoadOptions {
            std: StdLoad::Whole,
            ..Default::default()
        };
        let surface = Analysis::load("tests/std/probe.weir", &src, &FsLoader, whole);
        if let Err(e) = surface.program() {
            return Some(format!(
                "use {module} (surface): {}",
                surface.sources().show(e)
            ));
        }
        let all = items(&surface);
        let differ: Vec<String> = (items(&an).into_iter())
            .filter(|(name, text)| all.get(name) != Some(text))
            .map(|(name, _)| name)
            .collect();
        if !differ.is_empty() {
            return Some(format!(
                "use {module}: elaborated otherwise from a .w: {differ:?}"
            ));
        }
        let differ: Vec<String> = (items(&lazy).into_iter())
            .filter(|(name, text)| all.get(name) != Some(text))
            .map(|(name, _)| name)
            .collect();
        (!differ.is_empty())
            .then(|| format!("use {module}: elaborated otherwise when lazy: {differ:?}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// What a std `const fn` may run is its own module's functions: `weir check` reads std as
/// headers but a module whose interface declares a `const fn` (`committed_interfaces`), so a
/// function of another module one ran would be bodiless when a dependent's `const` runs it
/// (decision 92).
fn std_const_fns_run_only_their_own_module() {
    use weir::check::ConstGraph;
    use weir::syntax::{Evaluable, ItemRef};
    let marked: Vec<String> = (modules().into_iter())
        .filter(|m| {
            let text = std::fs::read_to_string(Path::new(ROOT).join(m)).expect("std module");
            text.contains("const fn ")
        })
        .collect();
    assert!(!marked.is_empty(), "std marks no function");
    let fails: Vec<String> = common::par_map(&marked, |m| {
        let module = m.trim_end_matches(".weir").replace('/', "::");
        let src = format!("use {module}::{{}};\nfn main() -> Int {{ 0 }}\n");
        let whole = LoadOptions {
            std: StdLoad::Whole,
            ..Default::default()
        };
        let an = Analysis::load("tests/std/probe.weir", &src, &FsLoader, whole);
        let prog = an.program().expect("elaborated");
        let graph = ConstGraph::new(prog);
        let fns: std::collections::HashMap<_, _> = (prog.items())
            .filter_map(|i| match i {
                ItemRef::Fn(f) => Some((i.span().item, f)),
                _ => None,
            })
            .collect();
        let out: Vec<String> = (fns.values())
            .filter(|f| f.evaluable == Evaluable::Declared)
            .flat_map(|f| {
                let reach = graph.run_reach(f.span.item);
                let away: Vec<String> = (reach.iter())
                    .filter_map(|i| fns.get(i))
                    .filter(|g| g.span.file != f.span.file && prog.std_files.contains(&g.span.file))
                    .map(|g| g.name.clone())
                    .collect();
                (!away.is_empty()).then(|| format!("{m}: `{}` runs {away:?}", f.name))
            })
            .collect();
        (!out.is_empty()).then(|| out.join("\n"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// Every built-in method the surface finds on a built-in type (`surface::builtin_methods`) has a
/// `#[builtin]` declaration in std, its documentation (surface.md §3 "Built-in declarations");
/// S-Builtin holds each declaration to a method the surface finds on its `impl`'s type.
fn builtin_methods_are_declared() {
    use weir::surface::read::{ast, parse};
    use weir::syntax::FileId;
    const HEADS: [&str; 23] = [
        "Int", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "f32",
        "f64", "Simd", "Mask", "Option", "Arena", "Tracked", "Pool", "Str", "[u8]", "Atomic",
        "Mutex",
    ];
    let mut declared = std::collections::BTreeSet::new();
    for m in modules() {
        let text = std::fs::read_to_string(Path::new(ROOT).join(&m)).expect("read std module");
        let (node, _) = parse::parse(FileId::ENTRY, &text);
        let file =
            parse::build(FileId::ENTRY, &text, &node).unwrap_or_else(|e| panic!("{m}: {e:?}"));
        for item in &file.items {
            if let ast::ItemKind::Impl(imp) = &item.kind {
                declared.extend(imp.builtins.iter().map(|b| b.name.name.clone()));
            }
        }
    }
    let missing: std::collections::BTreeSet<&str> = (HEADS.iter())
        .flat_map(|h| weir::surface::builtin_methods(h))
        .filter(|m| !declared.contains(*m))
        .collect();
    assert!(
        missing.is_empty(),
        "built-in methods no `#[builtin]` method of std declares: {missing:?}"
    );
}

/// Every method and const of a prelude type is `pub`, with its entry in the committed `.iface`
/// of its module, where a program's names find it (decision 8700); and no std file writes a
/// reserved identifier, so a program builds std's trees without scanning for one
/// (`parse::build_std`).
fn std_prelude_items_are_in_their_ifaces() {
    use weir::surface::read::{ast, parse};
    use weir::syntax::FileId;
    for m in modules() {
        let text = std::fs::read_to_string(Path::new(ROOT).join(&m)).expect("read std module");
        let (node, errors) = parse::parse(FileId::ENTRY, &text);
        assert!(errors.is_empty(), "{m}: {errors:?}");
        let file = parse::build(FileId::ENTRY, &text, &node);
        let file = file.unwrap_or_else(|e| panic!("{m}: {e:?}"));
        // The prelude types this module is the home of: several share `std::num`.
        let tys: Vec<&str> = (weir::surface::PRELUDE_TYPE_MODULES.iter())
            .filter(|(_, path)| m == format!("std/{}.weir", path[1..].join("/")))
            .map(|(ty, _)| *ty)
            .collect();
        if tys.is_empty() {
            continue;
        }
        let iface = std::fs::read_to_string(Path::new(ROOT).join(&m).with_extension("iface"))
            .expect("read std iface");
        let entry = |ty: &str, kind: &str, name: &str| {
            let at = format!("pub {kind} {ty}__{name}");
            // The name ends at its parameters, its type parameters, its capability parameters
            // (`f64__clamp[Panic: Panic](…)`) or a const's type.
            (iface.lines()).any(|l| {
                l.strip_prefix(&at)
                    .is_some_and(|r| r.starts_with(['(', '<', '[', ':']))
            })
        };
        for item in &file.items {
            let ast::ItemKind::Impl(imp) = &item.kind else {
                continue;
            };
            let head = text[imp.ty.span.lo as usize..imp.ty.span.hi as usize]
                .split('<')
                .next()
                .map(str::trim);
            let Some(ty) = head.filter(|h| imp.trait_.is_none() && tys.contains(h)) else {
                continue;
            };
            for (public, f) in &imp.methods {
                assert!(
                    *public
                        && (entry(ty, "fn", &f.name.name) || entry(ty, "const fn", &f.name.name)),
                    "{m}: `{ty}::{}`",
                    f.name.name
                );
            }
            for (public, c) in &imp.consts {
                assert!(
                    *public && entry(ty, "const", &c.name.name),
                    "{m}: `{ty}::{}`",
                    c.name.name
                );
            }
        }
    }
}

/// std/num.weir is what scripts/num.py writes from its one template per integer type: an edit
/// to the module goes through the script (`python3 scripts/num.py --write`).
fn num_module_is_generated() {
    let out = Command::new("python3")
        .current_dir(ROOT)
        .args(["scripts/num.py", "--check"])
        .output()
        .expect("run python3 scripts/num.py");
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// The `usize` (or `u8`) value of each top-level `const NAME: T = V;` of `src`, by name.
fn consts(src: &str) -> BTreeMap<String, usize> {
    (src.lines())
        .filter_map(|l| l.strip_prefix("const "))
        .filter_map(|l| {
            let (name, rest) = l.split_once(':')?;
            let (_, v) = rest.split_once('=')?;
            let v = v.trim().strip_suffix(';')?;
            Some((name.trim().to_string(), v.parse().ok()?))
        })
        .collect()
}

/// `AtimeSec` as `ATIME_SEC`: a field's `Debug` name as its std constant spells it.
fn screaming(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() && i > 0 {
            out.push('_');
        }
        out.push(c.to_ascii_uppercase());
    }
    out
}

/// The field after `f`, `None` after the last: an exhaustive `match`, so a field added to the
/// record fails to compile here until the chain names it.
fn next_stat(f: StatField) -> Option<StatField> {
    use StatField::*;
    match f {
        Mask => Some(Mode),
        Mode => Some(Nlink),
        Nlink => Some(Uid),
        Uid => Some(Gid),
        Gid => Some(Blksize),
        Blksize => Some(Ino),
        Ino => Some(Size),
        Size => Some(Blocks),
        Blocks => Some(Dev),
        Dev => Some(Rdev),
        Rdev => Some(AtimeSec),
        AtimeSec => Some(AtimeNsec),
        AtimeNsec => Some(MtimeSec),
        MtimeSec => Some(MtimeNsec),
        MtimeNsec => Some(CtimeSec),
        CtimeSec => Some(CtimeNsec),
        CtimeNsec => Some(BtimeSec),
        BtimeSec => Some(BtimeNsec),
        BtimeNsec => None,
    }
}

fn next_addr(f: AddrField) -> Option<AddrField> {
    match f {
        AddrField::Family => Some(AddrField::Port),
        AddrField::Port => Some(AddrField::Ip),
        AddrField::Ip => Some(AddrField::Scope),
        AddrField::Scope => None,
    }
}

/// std decodes the device's records by one `const` per field (`STAT_<FIELD>` in std/fs.weir,
/// `ADDR_<FIELD>` in std/ip.weir), each the offset `syntax::StatField::span` and
/// `syntax::AddrField::span` give, the one statement of both layouts (systems.md §27.2, §27.3);
/// the lengths and the family bytes likewise. A width the decoder reads wrong shows as a
/// wrong value in tests/std/fs_metadata.weir and ip_values.weir.
fn record_layouts_match_the_device() {
    let read = |p: &str| std::fs::read_to_string(Path::new(ROOT).join(p)).expect("read std");
    let fs = consts(&read("std/fs.weir"));
    let ip = consts(&read("std/ip.weir"));
    let mut wrong = Vec::new();
    let mut check = |set: &BTreeMap<String, usize>, name: String, want: usize| {
        if set.get(&name) != Some(&want) {
            wrong.push(format!(
                "{name}: std has {:?}, the device {want}",
                set.get(&name)
            ));
        }
    };
    let mut f = Some(StatField::Mask);
    while let Some(field) = f {
        let name = format!("STAT_{}", screaming(&format!("{field:?}")));
        check(&fs, name, field.span().0);
        f = next_stat(field);
    }
    check(&fs, "STAT_LEN".into(), StatField::LEN);
    let mut a = Some(AddrField::Family);
    while let Some(field) = a {
        let name = format!("ADDR_{}", screaming(&format!("{field:?}")));
        check(&ip, name, field.span().0);
        a = next_addr(field);
    }
    check(&ip, "ADDR_LEN".into(), AddrField::LEN);
    check(&ip, "ADDR_LEN_V6".into(), AddrField::LEN_V6);
    check(&ip, "ADDR_IPV4".into(), usize::from(AddrField::IPV4));
    check(&ip, "ADDR_IPV6".into(), usize::from(AddrField::IPV6));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Each committed `.iface` is exactly what `weir interface --bless` writes for its module:
/// a body below its entry passes `check`, but std commits its precise interfaces. Module `m` is
/// blessed in a copy of std, where every `.iface` then reads as committed, and none is new.
fn interface_is_exact(m: &str) -> Result<(), String> {
    let dir = Path::new(ROOT).join("std");
    let scratch = Scratch::new("std-iface");
    let copy = scratch.join("std");
    for p in tree(&dir) {
        let to = copy.join(&p);
        std::fs::create_dir_all(to.parent().expect("parent")).expect("mkdir");
        std::fs::copy(dir.join(&p), to).expect("copy std file");
    }
    let (code, text) = weir_in(scratch.path(), &["interface", "--bless", m]);
    if code != 0 {
        return Err(format!("weir interface --bless {m}: exit {code}\n{text}"));
    }
    let mut fails = Vec::new();
    let ifaces = tree(&copy)
        .into_iter()
        .filter(|p| p.extension().is_some_and(|x| x == "iface"));
    for p in ifaces {
        let blessed = std::fs::read_to_string(copy.join(&p)).expect("read blessed iface");
        match std::fs::read_to_string(dir.join(&p)) {
            Ok(committed) if committed == blessed => {}
            Ok(committed) => fails.push(format!(
                "std/{}: committed\n{committed}\nblessed\n{blessed}",
                p.display()
            )),
            Err(_) => fails.push(format!("std/{}: blessed but not committed", p.display())),
        }
    }
    match fails.is_empty() {
        true => Ok(()),
        false => Err(fails.join("\n\n")),
    }
}

/// A program of `tests/std/`, by its path from the repository root, and its text.
type StdProgram = (String, String);

/// The programs of `tests/std/`.
fn programs() -> Vec<StdProgram> {
    let files = common::case_files_ext(Path::new(ROOT), "tests/std", "weir");
    assert!(!files.is_empty(), "no programs in tests/std/");
    (files.into_iter())
        .map(|f| {
            let src = std::fs::read_to_string(&f).expect("read program");
            let path = f.strip_prefix(ROOT).unwrap_or(&f).display().to_string();
            (path, src)
        })
        .collect()
}

/// Whether the program's `#[test]`s are all it has to run.
fn has_no_main(src: &str) -> bool {
    !src.lines().any(|l| l.starts_with("fn main("))
}

/// How a program is loaded with every body: as a library where it has no `main`.
fn whole_load(src: &str) -> LoadOptions {
    LoadOptions {
        library: has_no_main(src),
        ..Default::default()
    }
}

/// The program is accepted with std read as headers, as `weir check` reads it, prints its
/// footer under `weir run`, which loads every body, and passes each of its `#[test]`s as
/// `weir test` runs them (an outcome value; systems.md §13.1). One with no `main` has its tests
/// alone, and no footer.
fn prints_its_footer((path, src): &StdProgram) -> Result<(), String> {
    let tests_alone = has_no_main(src);
    let headers = LoadOptions {
        headers: true,
        library: tests_alone,
        imports: false,
        std: StdLoad::Reached,
        partial: weir::surface::Partial::Dropped,
        blessing: false,
    };
    let an = Analysis::load(path, src, &FsLoader, headers);
    let sm = an.sources();
    let mut diags: Vec<String> = match an.report() {
        Ok(r) => r.diags.iter().map(|d| sm.show(d).to_string()).collect(),
        Err(e) => vec![sm.show(e).to_string()],
    };
    if diags.is_empty() {
        let packages = Packages::of(&an).expect("manifests read");
        let more = packages.diagnostics(&an);
        diags.extend(more.iter().map(weir::diagnostics::Diagnostic::short));
    }
    if !diags.is_empty() {
        return Err(format!("weir check:\n{}", diags.join("\n")));
    }
    let an = Analysis::load(path, src, &FsLoader, whole_load(src));
    let got = match an.accepted() {
        Some(idx) => {
            let tests: Vec<_> = (idx.program().fns.iter()).filter(|f| f.test).collect();
            if tests_alone && tests.is_empty() {
                return Err("neither a `main` nor a `#[test]`".to_string());
            }
            for t in tests {
                let none = interp::Forced::Made(&[]);
                let r = interp::run_path(&idx, &t.name, Limits::default(), none, None).0;
                if !matches!(&r, interp::RunResult::Outcome { outcome, .. }
                    if matches!(outcome, interp::Outcome::Value(_)))
                {
                    let r = an.sources().show(&r);
                    return Err(format!("test {} failed:\n{r}", t.name));
                }
            }
            if tests_alone {
                String::new()
            } else {
                (an.sources().show(&interp::run(&idx, Limits::default()))).to_string()
            }
        }
        _ => "rejected when every body is loaded".to_string(),
    };
    let expected = footer(src).unwrap_or_default();
    match same_output(&got, &expected) {
        true => Ok(()),
        false => Err(format!("expected\n{expected}\ngot\n{got}")),
    }
}

/// A doc test of std (surface.md §15): the module file it is in, from the repository root, and
/// the test.
type StdDoc = (String, DocTest);

/// The doc tests of std's modules, in module and line order.
fn doc_tests(modules: &[String]) -> Vec<StdDoc> {
    let mut out = Vec::new();
    for m in modules {
        let src = std::fs::read_to_string(Path::new(ROOT).join(m)).expect("read std module");
        let module = m.trim_end_matches(".weir").replace('/', "::");
        out.extend(
            doc::doctest::tests(&src, &module)
                .into_iter()
                .map(|t| (m.clone(), t)),
        );
    }
    out
}

/// A doc test of std checks, runs and prints its `//> ` lines as its fence says, its program
/// saved as `main.weir` at the repository root (`cli::testing::judge`), within the one million
/// steps every program here runs in.
fn doc_test_passes((file, t): &StdDoc) -> Result<(), String> {
    let at = Placement {
        entry: "main.weir",
        file,
        layout: Layout::Human,
    };
    let judged = testing::judge(t, &at, &FsLoader, Limits::default());
    match judged.exit {
        Exit::Ok => Ok(()),
        exit => Err(format!(
            "doc {} ({file}:{}): exit {}\n{}",
            t.item,
            t.line,
            exit.code(),
            judged.report
        )),
    }
}

/// The program runs only where its check ran code: every path, up to 64 of them, is a walk of
/// the check's run-order graph (`weir::conform`). The graph and the report come from one check
/// pass (`Analysis::run_graph`), whose report must be the plain check's.
fn conforms((path, src): &StdProgram) -> Result<(), String> {
    let load = || Analysis::load(path, src, &FsLoader, whole_load(src));
    let an = load();
    an.run_graph().expect("parses");
    let plain = load();
    let cold = (plain.report(), plain.program());
    same(
        &Shown::of(cold.0.expect("parses"), cold.1.expect("parses")),
        an.report().unwrap(),
        an.program().unwrap(),
    )
    .map_err(|e| format!("the one-pass report differs: {e}"))?;
    let Some(idx) = an.accepted() else {
        return Err("rejected".to_string());
    };
    let entries: Vec<&str> = if has_no_main(src) {
        (idx.program().fns.iter())
            .filter(|f| f.test)
            .map(|f| f.name.as_str())
            .collect()
    } else {
        vec!["main"]
    };
    let mut walk = Walk::default();
    for entry in entries {
        interp::explore(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::paths(64),
            Reduction::None,
            Some(&mut walk),
        );
    }
    common::conforms(&an, &walk)
}

/// `std::sim::world` is a deterministic executor (decision 1221): each `tests/std/sim*.weir`
/// program, its worlds' tasks included, runs one schedule, so `weir explore` runs one path. Under
/// `net_world` the network's order, faults, short counts and latency are the seed's draws too
/// (decisions 1760, 1761), so no device choice is left. A file of tests alone has nothing to run here.
fn world_programs_explore_one_outcome() {
    let sims: Vec<(String, String)> = (programs().into_iter())
        .filter(|(p, src)| {
            Path::new(p)
                .file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with("sim"))
                && src.lines().any(|l| l.starts_with("fn main("))
        })
        .collect();
    assert!(sims.len() >= 3, "no world programs in tests/std/");
    let fails: Vec<String> = common::par_map(&sims, |(path, src)| {
        let an = Analysis::load(path, src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            ExploreBudget::paths(64),
            Reduction::None,
            None,
        );
        (!(ex.exhaustive() && ex.inconclusive == 0 && ex.paths == 1 && ex.outcomes.len() == 1))
            .then(|| format!("{path}: {} paths, outcomes {:?}", ex.paths, ex.outcomes))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// `Draws::Search` (decisions 4001, 4003): a world's draws are `weir explore` choice points within
/// a per-path budget of rare arms, so `tests/std/search_*.weir` explore to every outcome the
/// budget reaches: the lost update and the whole count (`search_schedule.weir`), the echo and
/// the reply a program-placed fault point drops (`search_fault_point.weir`), the one sum of a
/// `std::sync::Channel` whose senders and receivers park and wake one another
/// (`search_channel.weir`), every length a crash of `disk_world` can leave a file at, its name
/// lost (the boot starts over) or its writes lost, torn or kept (`search_disk_crash.weir`), and
/// what a failed sync leaves (`search_failed_sync.weir`): its writes still read (44), lost by a
/// crash after a retried sync succeeded (40), or, its rare arm, evicted at once (0); each in a
/// fixed number of paths. A cut (`search_net_cut.weir`, systems.md §21.18) isolates a node from
/// the other for 30 ticks while the test's client still reaches it (1), beside a plain failure
/// (2) and the history with none (0). A node's crash settles only its own process's unsynced
/// writes (`search_crash_one_process.weir`, gap 90): the other node reads its 3 bytes back. A
/// failed sync is reported to every descriptor open at it, and a later name change writes its
/// directory again (`search_shared_dir_sync.weir`, decisions 5415–5416): no directory a node was
/// told was durable is lost by another node's crash. A half-close (`search_net_half_close.weir`,
/// systems.md §27.7): every order of a port-0 server's and its client's completions ends with
/// the server's answer to a request whose end the client's `Shutdown::Write` marked. A rename to
/// a name above its directory under `disk_world`'s faults (`search_rename_escape.weir`, decision
/// 12460) is `LeavesDirectory` on every history, never `CrossesDevices`. `std::durable` loses no
/// settled step: with a charge refused twice, a crash after any change to the disk or a power cut
/// between tries runs no step again that the workflow went past, and makes each side effect once
/// (`search_durable_retry.weir`); on a disk that also fails, fills and comes up short, every
/// history ends in the receipt, in `open_journal`'s error or in `JournalFile`'s halt before the
/// answer is returned, never with a settled step run again (`search_durable_disk.weir`). A
/// workflow shipping with its count of tries at the charge never halts and ships with one count,
/// that of the run whose charge was journaled, which every replay answers: 3 when the charge's
/// record kept its two refusals (`search_durable_refusals.weir`). A crash at a `close` with
/// something to bring to the disk leaves each state a crash at a write does, a bit each
/// (`search_close_crash.weir`, decision 16198), and never one a `close` answered `Ok` for. A
/// `Channel` whose value and close come before either of two receivers is queued, their
/// notifications kept as one, leaves neither waiting (`search_channel_close.weir`): one of
/// its histories did.
const SEARCHED_WORLDS: [Searched; 20] = [
    Searched {
        path: "tests/std/search_close_crash.weir",
        paths: 22,
        want: &[
            "value 1", "value 64", "value 4", "value 2", "value 8", "value 16",
        ],
    },
    Searched {
        path: "tests/std/search_schedule.weir",
        paths: 6,
        want: &["value 1", "value 2"],
    },
    Searched {
        path: "tests/std/search_fault_point.weir",
        paths: 6,
        want: &["value 4", "value 0"],
    },
    Searched {
        path: "tests/std/search_channel.weir",
        paths: 10771,
        want: &["value 66"],
    },
    Searched {
        path: "tests/std/search_channel_close.weir",
        paths: 158,
        want: &["value 4"],
    },
    Searched {
        path: "tests/std/search_node_tasks.weir",
        paths: 4,
        want: &["value 2", "value -1"],
    },
    Searched {
        path: "tests/std/search_net_cut.weir",
        paths: 20,
        want: &["value 0", "value 2", "value 1"],
    },
    Searched {
        path: "tests/std/search_disk_crash.weir",
        paths: 26,
        want: &[
            "value 9", "value 2", "value 6", "value 4", "value 0", "value 1",
        ],
    },
    Searched {
        path: "tests/std/search_failed_sync.weir",
        paths: 34,
        want: &[
            "value 94", "value 89", "value 44", "value 40", "value 90", "value 0", "value 92",
        ],
    },
    Searched {
        path: "tests/std/search_crash_one_process.weir",
        paths: 4,
        want: &["value 3"],
    },
    Searched {
        path: "tests/std/search_shared_dir_sync.weir",
        paths: 25,
        want: &["value 3", "value 2", "value 1", "value 0"],
    },
    Searched {
        path: "tests/std/search_net_deadline.weir",
        paths: 12,
        want: &["value 6", "value 1", "value 2"],
    },
    Searched {
        path: "tests/std/search_net_reorder.weir",
        paths: 7,
        want: &["value 123", "value 132", "value 213"],
    },
    Searched {
        path: "tests/std/search_net_udp.weir",
        paths: 7,
        want: &[
            "value 12",
            "value 122",
            "value 1",
            "value 21",
            "value 112",
            "value 2",
        ],
    },
    Searched {
        path: "tests/std/search_net_half_close.weir",
        paths: 6,
        want: &["value 4"],
    },
    Searched {
        path: "tests/std/search_rename_escape.weir",
        paths: 1,
        want: &["value 1"],
    },
    Searched {
        path: "tests/std/search_scope.weir",
        paths: 4,
        want: &["value 112"],
    },
    Searched {
        path: "tests/std/search_durable_retry.weir",
        paths: 256,
        want: &["value 2999"],
    },
    Searched {
        path: "tests/std/search_durable_refusals.weir",
        paths: 256,
        want: &["value 3", "value 1", "value 2"],
    },
    Searched {
        path: "tests/std/search_durable_disk.weir",
        paths: 582,
        want: &[
            "value 2999",
            "halt \"durable: the journal could not be read\"",
            "value -1",
            "halt \"durable: the journal could not be synced\"",
            "halt \"durable: the journal could not be written\"",
        ],
    },
];

/// A searched-world program, the paths its exploration runs and its outcomes in their order.
struct Searched {
    path: &'static str,
    paths: usize,
    want: &'static [&'static str],
}

/// The searched-world program `s` explores every history (`SEARCHED_WORLDS`).
fn explores_every_history(s: &Searched) -> Result<(), String> {
    let src = std::fs::read_to_string(Path::new(ROOT).join(s.path)).expect("read program");
    let an = Analysis::load(s.path, &src, &FsLoader, Default::default());
    let Some(idx) = an.accepted() else {
        return Err("rejected".to_string());
    };
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::default(),
        Reduction::None,
        None,
    );
    let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
    match ex.exhaustive() && ex.inconclusive == 0 && ex.paths == s.paths && got == s.want {
        true => Ok(()),
        false => Err(format!("{} paths, outcomes {got:?}", ex.paths)),
    }
}

/// `std::codec`'s two readers under searched damage (`tests/std/codec_search.weir`): every
/// position of a JSON and a binary encoding cut short there, or its byte replaced by each of
/// twelve, decodes to `Err` or to a value that round-trips, never a panic or a monitor's
/// violation: 1482 paths, each outcome 0.
fn decoders_survive_searched_corruption() {
    let path = "tests/std/codec_search.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().expect("codec_search.weir is accepted");
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::default(),
        Reduction::None,
        None,
    );
    let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
    assert!(
        ex.exhaustive() && ex.inconclusive == 0 && ex.paths == 1482 && got == ["value 0"],
        "{} paths, outcomes {got:?}",
        ex.paths
    );
}

/// A program, the text of its bug and of its fix, then the paths and outcomes of each.
type StorageCase = (
    &'static str,
    &'static str,
    &'static str,
    usize,
    &'static [&'static str],
    usize,
    &'static [&'static str],
);

/// Searched storage (systems.md §21.14): `weir explore` finds, as an outcome of -2, the store
/// bugs a disk's crashes and failed syncs expose, and passes each fix, a one-line change to the
/// program, on every history within the same budget: a log that retries a failed `sync`, after
/// which no sync makes the writes durable (`search_fsync_retry.weir`, `disk_world`); a file
/// replaced by a rename with no sync of its directory, which a crash takes back
/// (`search_dir_sync.weir`); a server in `net_world` whose disk (`disk_faults`) fails a sync
/// it retries (`search_net_disk.weir`); a `node` in `net_world` that acknowledges a write
/// before syncing it, which its crash loses (`search_node_disk.weir`, `Reboot.crash` calling
/// `lose_unsynced`); and a log whose recovery never compares its records' check bytes, which a
/// crash that tears a record's second half off, the file as long as if it were written, fools
/// (`search_torn_record.weir`).
fn storage_bugs_found_by_search() {
    let dir_sync = "Ok(1) => match d.rename(tmp, cur) {\n            Ok(_) => d.sync(),\n            Err(e) => Err(e),\n        },";
    let cases: [StorageCase; 5] = [
        (
            "tests/std/search_fsync_retry.weir",
            "tries < 3",
            "tries < 1",
            73,
            &["value 2", "value -2", "value -1"],
            65,
            &["value 2", "value -1"],
        ),
        (
            "tests/std/search_dir_sync.weir",
            "Ok(1) => d.rename(tmp, cur),",
            dir_sync,
            9,
            &["value 2", "value -2"],
            10,
            &["value 2"],
        ),
        (
            "tests/std/search_net_disk.weir",
            "tries < 3",
            "tries < 1",
            41,
            &["value 3", "value -2", "value 2", "value 1"],
            38,
            &["value 3", "value 2", "value 1"],
        ),
        (
            "tests/std/search_node_disk.weir",
            "    log.write_at(b, at) == Ok(1)\n",
            "    log.write_at(b, at) == Ok(1) && log.sync().is_ok()\n",
            13,
            &["value 3", "value -2"],
            13,
            &["value 3"],
        ),
        (
            "tests/std/search_torn_record.weir",
            "        if tag == 1 {",
            "        if tag == 1 && c == check(v) {",
            36,
            &["value 2", "value -2"],
            36,
            &["value 2"],
        ),
    ];
    let runs: Vec<(String, String, usize, &[&str])> = (cases.iter())
        .flat_map(|&(path, bug, fix, paths, want, fixed_paths, fixed_want)| {
            let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
            assert!(src.contains(bug), "{path}: no `{bug}`");
            let fixed = src.replacen(bug, fix, 1);
            [
                (path.to_string(), src, paths, want),
                (format!("{path} (fixed)"), fixed, fixed_paths, fixed_want),
            ]
        })
        .collect();
    let fails: Vec<String> = common::par_map(&runs, |(name, src, paths, want)| {
        let path = name.trim_end_matches(" (fixed)");
        let an = Analysis::load(path, src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{name}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
        );
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        (!(ex.exhaustive() && ex.inconclusive == 0 && ex.paths == *paths && got == *want))
            .then(|| format!("{name}: {} paths, outcomes {got:?}", ex.paths))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// A node crash finds what network faults cannot (decision 4314): `tests/std/search_crash.weir`'s
/// primary acknowledges a repeated request without forwarding it, right unless it crashed between
/// applying and forwarding. Under `Search(2)` with no crash point every history keeps the two
/// counters, which the test reads from the server tasks' borrowed atomics (decision 4313); with
/// one, `--stop-on-failure` finds the lost forward with one rare arm, explained as the crash.
fn searched_crash_finds_what_network_faults_cannot() {
    let path = "tests/std/search_crash.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let explore = |entry: &str| {
        interp::explore_on(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
            interp::StopOn::Failure,
        )
    };
    let calm = explore("network_faults_alone");
    assert!(
        calm.exhaustive() && calm.inconclusive == 0 && calm.paths == 1112,
        "{} paths, outcomes {:?}, failed {:?}",
        calm.paths,
        calm.outcomes,
        calm.failed
    );
    let crashed = explore("with_crashes");
    let failed = crashed.failed.expect("a crash loses the forward");
    let kinds: Vec<&str> = (failed.explained.arms.iter())
        .map(|d| d.kind.as_str())
        .collect();
    assert_eq!((crashed.paths, kinds), (10, vec!["crash"]));
}

/// Preemption points (systems.md §21.17): `tests/std/search_lost_wakeup.weir`'s check-then-wait
/// on a `Notify` loses the setter's `notify_all()` only when the setter runs between the waiter's
/// load and its wait. A world runs its tasks on one thread, so `Search(1)` finds it only through
/// the preemption point where `Notify::notified` begins: one rare arm, explained as `preempt`, and
/// a deadlock naming the waiter, parked in `notified`. With `notify_one()`, which keeps the wake-up,
/// every path ends at 1.
fn searched_preemption_finds_a_lost_wakeup() {
    let path = "tests/std/search_lost_wakeup.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let explore = |entry: &str| {
        interp::explore_on(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
            interp::StopOn::Failure,
        )
    };
    let racy = explore("racy");
    let failed = racy.failed.expect("a preemption loses the wake-up");
    let kinds: Vec<&str> = (failed.explained.arms.iter())
        .map(|d| d.kind.as_str())
        .collect();
    let within: Vec<Option<&str>> = (failed.explained.waiting.iter())
        .map(|w| w.within.as_deref())
        .collect();
    assert_eq!(kinds, vec!["preempt"]);
    assert_eq!(within.len(), 1, "{within:?}");
    assert!(
        within[0].is_some_and(|w| w.contains("notified")),
        "{within:?}"
    );
    let fixed = explore("fixed");
    let got: Vec<String> = (fixed.outcomes.iter())
        .map(|(o, ..)| o.to_string())
        .collect();
    assert!(
        fixed.exhaustive() && fixed.failed.is_none() && got == ["value 1"],
        "{} paths, outcomes {got:?}",
        fixed.paths
    );
}

/// Pauses at atomic operations (systems.md §21.17, decisions 4590–4594):
/// `tests/std/search_lost_update.weir`'s two tasks add one to a counter by a `load` then a `store`
/// with no suspension between, which one pause after the `load` breaks: `--stop-on-failure`
/// finds it with that one rare arm, a pause (`p` item) explained at the `load` in `bump`, and
/// its replay halts alike; `fetch_add` and a `compare_exchange` loop pass every history; a read
/// in one critical section and the write in the next is found after the first, and one
/// critical section passes.
fn searched_pause_finds_a_lost_update() {
    let path = "tests/std/search_lost_update.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let explore = |entry: &str| {
        interp::explore_on(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
            interp::StopOn::Failure,
        )
    };
    for (entry, after) in [("racy", "load"), ("split", "critical section")] {
        let failed = explore(entry)
            .failed
            .unwrap_or_else(|| panic!("{entry}: found"));
        let arms: Vec<(Space, &str, &str)> = (failed.explained.arms.iter())
            .map(|d| (d.space, d.kind.as_str(), d.did.as_str()))
            .collect();
        let did = format!("the other ready tasks ran after this {after}");
        assert_eq!(
            arms,
            vec![(Space::Pauses, "preempt", did.as_str())],
            "{entry}"
        );
        assert!(
            failed.coins.pauses.contains(&true),
            "{entry}: {}",
            failed.coins
        );
        let forced = interp::Forced::Path(&failed.coins);
        let (replay, _) = interp::run_path(&idx, entry, Limits::default(), forced, None);
        assert_eq!(replay, failed.run, "{entry}");
    }
    for entry in ["rmw", "cas", "whole"] {
        let ex = explore(entry);
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        assert!(
            ex.exhaustive() && ex.failed.is_none() && got == ["value 2"],
            "{entry}: {} paths, outcomes {got:?}",
            ex.paths
        );
    }
}

/// `net_world` runs what a round chose, not what a cancel readied (decision 4595):
/// `tests/std/search_net_cancel_ready.weir`. Stopping, a sleeper's cleanup spawns a task while the
/// server's `accept` is in flight (`spawned`); a node's end cancels two sleepers whose cleanups
/// wake a live task of another process (`ended`); a watcher paused after its load while the body
/// stops the world runs on, when cancelled, to a `park` readied at once (`paused`, its pause the
/// path `p0`). Before, `slot_take` handed out the readied task: the spawned task started and the
/// `accept`'s completion was cancelled next round, a halt (every path of `spawned`, the pause's
/// path of `paused`), and the second sleeper's cancel took the live task (every path of
/// `ended`). Now every path of each ends as the world asked.
fn net_world_runs_what_it_chose_not_what_a_cancel_readied() {
    let path = "tests/std/search_net_cancel_ready.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let cases = [
        ("spawned", 2, "value 1"),
        ("ended", 3, "value 2"),
        ("paused", 7, "value 3"),
    ];
    for (entry, paths, want) in cases {
        let ex = interp::explore(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
        );
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        assert!(
            ex.exhaustive() && ex.inconclusive == 0 && ex.paths == paths && got == [want],
            "{entry}: {} paths, outcomes {got:?}",
            ex.paths
        );
    }
    let paused = weir::coins::CoinPath::parse("p0").expect("a path");
    let forced = interp::Forced::Path(&paused);
    let (run, made) = interp::run_path(&idx, "paused", Limits::default(), forced, None);
    assert!(made.contains(&true), "p0 pauses the watcher");
    assert!(
        matches!(&run, interp::RunResult::Outcome { outcome, .. } if outcome.to_string() == "value 3"),
        "{run:?}"
    );
}

/// A cut heals one op a round (decision 6610): `tests/std/search_net_cut_heal.weir`. When a cut
/// that stalled two of a node's ops heals, `net_world` fails the oldest, hands its completion
/// out, and fails the next one the next round, before anything else runs. Before, the healing
/// round failed both and handed out only the first; the next round parked the second as a task,
/// and cancelled it, a halt `cancel of a completed op's continuation` (R-Device clause 7), when
/// its process had ended (`ended`, 7 of its 13 paths; `alive`, whose node returns later, 1 of
/// 13) or when the first one's task stopped the world (`stopped`, 3 of 13). Now every path of
/// each ends with the world stopped. (Natively the parked one read its completion as `Ok(0)`.)
fn net_world_heals_a_cut_one_op_a_round() {
    let path = "tests/std/search_net_cut_heal.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    for (entry, want) in [
        ("ended", "value 1"),
        ("stopped", "value 2"),
        ("alive", "value 3"),
    ] {
        let ex = interp::explore(
            &idx,
            entry,
            Limits::default(),
            ExploreBudget::default(),
            Reduction::None,
            None,
        );
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        assert!(
            ex.exhaustive() && ex.inconclusive == 0 && ex.paths == 13 && got == [want],
            "{entry}: {} paths, outcomes {got:?}",
            ex.paths
        );
    }
}

/// Cancellation on request (decisions 1440, 1762): `tests/std/pool_cancel.weir` (`std::task::Pool`)
/// ends in one outcome on every path `weir explore` runs, whichever worker runs which task and
/// whether a sleep in flight completes or is cancelled, all of them; `tests/std/net_stop.weir`
/// (`Evented` and `Blocking`) on each of its first 1000 paths, whether the acceptor's first
/// `accept` completes before the cancel request or not (its exploration outruns the budget).
fn stopping_programs_explore_one_outcome() {
    let cases = [
        ("tests/std/pool_cancel.weir", 4096, true),
        ("tests/std/net_stop.weir", 1000, false),
    ];
    let fails: Vec<String> = common::par_map(&cases, |&(path, paths, exhaustive)| {
        let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
        let an = Analysis::load(path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let budget = ExploreBudget::paths(paths);
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            budget,
            Reduction::None,
            None,
        );
        let ran = ex.exhaustive() || !exhaustive;
        (!(ran && ex.inconclusive == 0 && ex.outcomes.len() == 1))
            .then(|| format!("{path}: {} paths, outcomes {:?}", ex.paths, ex.outcomes))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// `std::task::Scope` on `std::task::Pool`'s workers (R-Held clause 11, R-Device clause 15): a
/// fork-join with nested scopes, a helper's fork and a task forking into its own scope
/// (`tests/std/pool_scope.weir`), an abort crossing a scope whose task parks forever
/// (`pool_scope_abort.weir`), the sweep sparing a task outside every scope
/// (`pool_scope_unrelated.weir`), `stop()` inside a scope (`pool_scope_stop.weir`) and the sweep's
/// pick with two scopes waiting (`pool_scope_two_waits.weir`), a cancel and a `stop()` reaching a
/// task asleep under `shield`, whose sleep runs out (`net_shield_sleep.weir`); on `std::net::Evented`'s, the body
/// running on after the sweep cancelled its scope's task (`net_scope_sleep_after_join.weir`) and
/// `U` (`net_scope_unrelated.weir`). Each ends in its one outcome on every interleaving
/// `weir explore` runs, all of them.
fn scope_programs_explore_one_outcome() {
    let cases = [
        "tests/std/pool_scope.weir",
        "tests/std/pool_scope_abort.weir",
        "tests/std/pool_scope_unrelated.weir",
        "tests/std/pool_scope_stop.weir",
        "tests/std/pool_scope_two_waits.weir",
        "tests/std/net_shield_sleep.weir",
        "tests/std/net_scope_sleep_after_join.weir",
        "tests/std/net_scope_unrelated.weir",
    ];
    let fails: Vec<String> = common::par_map(&cases, |&path| {
        let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
        let an = Analysis::load(path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            ExploreBudget::paths(4096),
            Reduction::None,
            None,
        );
        (!(ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1))
            .then(|| format!("{path}: {} paths, outcomes {:?}", ex.paths, ex.outcomes))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// What `ring_looks_again_at_a_moved_place` puts after `std::sync`'s own text.
const RING_BESIDE: &str = "
// Two values in a ring of two, and a task that takes the first beside one that asks whether there
// is any: there always is.
fn a_value_is_seen() -> Int with Alloc, Panic {
    let ring: Ring<Int> = Ring::new(2);
    let seen = atomic(1);
    for v in 0..2 { if let Claimed(p) = ring.claim() { ring.fill(p, v) } };
    world(0, Draws::Search(2), || {
        spawn(|| { if !ring.has_value() { seen.store(0, SeqCst) } });
        spawn(|| {
            let _ = ring.take();
        })
    });
    seen.load(SeqCst)
}

// The same of the room in an empty ring of two, beside a task that fills one place.
fn room_is_seen() -> Int with Alloc, Panic {
    let ring: Ring<Int> = Ring::new(2);
    let seen = atomic(1);
    world(0, Draws::Search(2), || {
        spawn(|| { if !ring.has_room() { seen.store(0, SeqCst) } });
        spawn(|| { if let Claimed(p) = ring.claim() { ring.fill(p, 1) } })
    });
    seen.load(SeqCst)
}

fn main() -> Int with Alloc, Panic {
    a_value_is_seen() * 10 + room_is_seen()
}
";

/// `std::sync`'s `Ring`: a receiver that asks whether a value is left while a `try_recv` takes one
/// of two is told yes, and a sender of the room beside a `try_send`, on every history. Told no, it
/// passed no notification on and another task slept beside the value: `head` is read, then the word
/// of the slot it names, which had moved on. A searched world stops no task inside std (src/interp/
/// pause.rs `Point`), so the module's own text, with nothing `pub` and std's names in full, is the
/// program explored, in a package that grants it `unsafe`.
fn ring_looks_again_at_a_moved_place() {
    let module = std::fs::read_to_string(Path::new(ROOT).join("std/sync.weir")).expect("read std");
    let mut src = String::from("use std::sim::{Draws, world};\n");
    for line in module.lines() {
        let item = line.trim_start();
        let indent = &line[..line.len() - item.len()];
        src += &match (item.strip_prefix("use "), item.strip_prefix("pub ")) {
            (Some(path), _) if indent.is_empty() => format!("use std::{path}\n"),
            (_, Some(item)) => format!("{indent}{item}\n"),
            _ => format!("{line}\n"),
        };
    }
    src += RING_BESIDE;
    let dir = Scratch::new("std-ring");
    std::fs::write(dir.join("weir.pkg"), "package inside\nunsafe sync\n").expect("write weir.pkg");
    let path = dir.join("sync.weir");
    std::fs::write(&path, &src).expect("write the program");
    let path = path.to_str().expect("a UTF-8 scratch path");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = (an.accepted()).unwrap_or_else(|| panic!("std/sync.weir as a program: rejected"));
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::paths(1024),
        Reduction::None,
        None,
    );
    let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
    assert!(
        ex.exhaustive() && ex.inconclusive == 0 && got == ["value 11"] && ex.paths > 20,
        "{} paths, outcomes {got:?}",
        ex.paths
    );
}

/// `std::sync::Channel` on `std::task::Pool`'s two workers: `tests/std/pool_channel_explore.weir`
/// (one producer, two consumers, a channel of one slot) ends in its one outcome on every
/// interleaving `weir explore` runs under sleep sets, all of them: each value received exactly
/// once, no race on the ring's slots, no task left parked.
fn channel_program_explores_one_outcome() {
    let path = "tests/std/pool_channel_explore.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::paths(8192),
        Reduction::SleepSets,
        None,
    );
    assert!(
        ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1 && ex.paths > 1000,
        "{path}: {} paths, outcomes {:?}",
        ex.paths,
        ex.outcomes
    );
}

/// A timed-wait program and the outcomes its exploration ends in, each with its path count when
/// `counted`.
struct Timed {
    path: &'static str,
    counted: bool,
    want: &'static [&'static str],
}

/// `std::sync`'s timed waits (systems.md §27.6) on `std::task::Pool`'s two workers, every
/// interleaving `weir explore` runs under sleep sets, all of them: a value and a notification
/// racing their waits' deadlines are each found exactly once, by the wait or after it
/// (`tests/std/pool_timed_race.weir`, 11 on every path, as its native runs print), and where
/// (`tests/std/timed_race_paths.weir`, the paths of each outcome counted, since on some the
/// value comes between the wait leaving the queue and `recv_timeout`'s last look, which alone
/// takes it there: without the last look 218 paths answered 11 in place of 229, before a wait's
/// look at `Notify`'s last ticket ahead of its lock added three); a
/// `stop()` landing anywhere among a timed receive, a timed notification wait, the send, the
/// notify and the wakes loses neither, and a channel closed under a timed receive answers
/// `Closed`, or `Timeout` where the device ran the timer out first, never a value and never a
/// wait left parked (`tests/std/pool_timed_cancel.weir`, 111 and 211); a `stop()` under
/// `net::Evented` cancels a task in a 10 s timed wait, whose timer never completes first
/// (`tests/std/evented_timed_stop.weir`); a signal ends the child another thread waits for, or the
/// child's own end was first (`tests/std/command_raced_signal.weir`); a wait for signals that another
/// thread sends takes each once, the lowest there first (`tests/std/signal_raced.weir`).
const TIMED_WAITS: [Timed; 6] = [
    Timed {
        path: "tests/std/pool_timed_race.weir",
        counted: false,
        want: &["value 11"],
    },
    Timed {
        path: "tests/std/timed_race_paths.weir",
        counted: true,
        want: &[
            "value 1100: 323 paths",
            "value 110: 367 paths",
            "value 11: 232 paths",
        ],
    },
    Timed {
        path: "tests/std/pool_timed_cancel.weir",
        counted: false,
        want: &["value 111", "value 211"],
    },
    Timed {
        path: "tests/std/evented_timed_stop.weir",
        counted: false,
        want: &["value 0"],
    },
    Timed {
        path: "tests/std/command_raced_signal.weir",
        counted: false,
        want: &["value 1003", "value 271"],
    },
    Timed {
        path: "tests/std/signal_raced.weir",
        counted: false,
        want: &["value 1502", "value 215"],
    },
];

/// The timed-wait program `t` explores to its outcomes (`TIMED_WAITS`).
fn explores_its_timed_outcomes(t: &Timed) -> Result<(), String> {
    let src = std::fs::read_to_string(Path::new(ROOT).join(t.path)).expect("read program");
    let an = Analysis::load(t.path, &src, &FsLoader, Default::default());
    let Some(idx) = an.accepted() else {
        return Err("rejected".to_string());
    };
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::paths(20000),
        Reduction::SleepSets,
        None,
    );
    let mut got: Vec<String> = (ex.outcomes.iter())
        .map(|(o, n, _)| match t.counted {
            true => format!("{o}: {n} paths"),
            false => o.to_string(),
        })
        .collect();
    got.sort();
    match ex.exhaustive() && ex.inconclusive == 0 && got == t.want {
        true => Ok(()),
        false => Err(format!("{} paths, outcomes {got:?}", ex.paths)),
    }
}

/// `std::sync::Watch` (decision 4421) on `std::task::Pool`'s two workers:
/// `tests/std/pool_watch_explore.weir` (one sender, two watchers) ends in its one outcome on
/// every interleaving `weir explore` runs under sleep sets, all of them: wherever a send falls
/// between a watcher's look and its wait, both watchers see the last value and none is left
/// parked. The same program written as a check followed by `Notify::notified()` loses a watcher
/// on 95 of its 389 paths. `tests/std/net_watch.weir` runs `Watch` on `std::net`'s `Evented` and
/// `Blocking`, natively too (`std_net_programs_real_backends`); its `Blocking` half's 256 threads
/// put its exploration out of reach.
fn watch_program_explores_one_outcome() {
    let path = "tests/std/pool_watch_explore.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::paths(4096),
        Reduction::SleepSets,
        None,
    );
    assert!(
        ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1 && ex.paths > 500,
        "{path}: {} paths, outcomes {:?}",
        ex.paths,
        ex.outcomes
    );
}

/// `std::task::Join` (docs/research/task-values.md): every path `weir explore` runs, all of them,
/// ends in the program's one outcome: N children's joined values summed in searched worlds, the
/// joins landing before and after the sets (`search_join.weir`); two children on `Pool`'s two
/// workers, wherever a `set` falls between the joiner's look and its wait
/// (`pool_join_explore.weir`); and `stop()`, which cancels the joiner at its wait on every path
/// (`pool_join_stop.weir`).
fn join_programs_explore_one_outcome() {
    let cases = [
        "tests/std/search_join.weir",
        "tests/std/pool_join_explore.weir",
        "tests/std/pool_join_stop.weir",
    ];
    let fails: Vec<String> = common::par_map(&cases, |&path| {
        let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
        let an = Analysis::load(path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            ExploreBudget::paths(4096),
            Reduction::None,
            None,
        );
        (!(ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1 && ex.paths > 30))
            .then(|| format!("{path}: {} paths, outcomes {:?}", ex.paths, ex.outcomes))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// The task primitives of round r10450 on `std::task::Pool`'s two workers: every interleaving
/// `weir explore` runs under sleep sets, all of them, ends in each program's one outcome, with no
/// deadlock (a task left parked), no lost wake-up and no double drop. `Channel` and `Join`
/// carrying values that own memory, each destroyed exactly once, queued ones by the channel
/// (`pool_channel_owned`, `pool_join_owned`); the channel's tries (`pool_channel_try`);
/// `Semaphore` handing its permit in turn, and keeping it from a task cancelled while it waits
/// (`pool_semaphore`, `pool_semaphore_stop`); its `Permit` released once on each path, by hand,
/// by an error exit, by a cancelled wait it is held across and by a panic that ends its task
/// (`pool_permit`, `pool_permit_cancel`, `pool_permit_panic`); `OnceCell::get_or_init` running
/// one initializer,
/// and another after one aborts (`pool_once_init`, `pool_once_init_panic`); `join_any` and
/// `join_all` (`pool_join_any`). The least path count says the race was explored.
fn task_primitive_programs_explore_one_outcome() {
    let cases = [
        ("tests/std/pool_channel_owned.weir", 300),
        ("tests/std/pool_join_owned.weir", 50),
        ("tests/std/pool_channel_try.weir", 500),
        ("tests/std/pool_semaphore.weir", 200),
        ("tests/std/pool_semaphore_stop.weir", 80),
        ("tests/std/pool_permit.weir", 200),
        ("tests/std/pool_permit_cancel.weir", 250),
        ("tests/std/pool_permit_panic.weir", 100),
        ("tests/std/pool_once_init.weir", 40),
        ("tests/std/pool_once_init_panic.weir", 25),
        ("tests/std/pool_join_any.weir", 150),
    ];
    let fails: Vec<String> = common::par_map(&cases, |&(path, least)| {
        let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
        let an = Analysis::load(path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            "main",
            Limits::default(),
            ExploreBudget::paths(8192),
            Reduction::SleepSets,
            None,
        );
        let one = ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1;
        (!(one && ex.paths > least))
            .then(|| format!("{path}: {} paths, outcomes {:?}", ex.paths, ex.outcomes))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// `std::lockfree` (decision 2280): `tests/std/lockfree.weir`'s two threads insert, remove, read
/// and collect beside each other, and every interleaving `weir explore` runs, all of them, ends
/// in its one outcome: no read of a freed node (`raw`), no race with a free or a publication
/// (`data-race`, which compares field reads through `ptr_ref` with frees: decision 2281).
fn lockfree_program_explores_one_outcome() {
    let path = "tests/std/lockfree.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let an = Analysis::load(path, &src, &FsLoader, Default::default());
    let idx = an.accepted().unwrap_or_else(|| panic!("{path}: rejected"));
    let ex = interp::explore(
        &idx,
        "main",
        Limits::default(),
        ExploreBudget::paths(4096),
        Reduction::None,
        None,
    );
    assert!(
        ex.exhaustive() && ex.inconclusive == 0 && ex.outcomes.len() == 1 && ex.paths > 100,
        "{path}: {} paths, outcomes {:?}",
        ex.paths,
        ex.outcomes
    );
}

/// `std::sync::Notify` and `Channel` under `stop()` (round r10927): each `#[test]` of
/// `tests/std/pool_notify_cancel.weir` passes on every path `weir explore` runs, all of them, so
/// a task cancelled while it waits takes no notification with it wherever the stop lands. The
/// least path count says the race was explored.
fn notify_cancel_tests_explore_to_a_pass() {
    let path = "tests/std/pool_notify_cancel.weir";
    let src = std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program");
    let cases = [
        ("a_cancelled_receiver_leaves_the_value_to_a_live_one", 1000),
        ("a_cancelled_sender_leaves_the_room_to_a_live_one", 1000),
        ("two_notifications_after_a_cancelled_waiter_wake_two", 100),
        (
            "a_notification_taken_by_a_cancelled_waiter_is_passed_on",
            200,
        ),
    ];
    let fails: Vec<String> = common::par_map(&cases, |&(test, least)| {
        let an = Analysis::load(path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            test,
            Limits::default(),
            ExploreBudget::paths(4096),
            Reduction::None,
            None,
        );
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        let pass = got.len() == 1 && got[0].starts_with("value");
        (!(ex.exhaustive() && ex.inconclusive == 0 && pass && ex.paths > least))
            .then(|| format!("{test}: {} paths, outcomes {got:?}", ex.paths))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// A scope's cancel (`Fork::cancel_scope`, `race`, `race_within`; round r14500): each `#[test]`
/// of `tests/std/pool_scope_cancel.weir` (`Pool`'s two workers), `sim_scope_cancel.weir`
/// (`world`, whose deadlock panic fails a test the cancel did not end),
/// `sim_net_scope_cancel.weir` (`net_world`, a socket `recv`), and `net_scope_cancel.weir`'s
/// `main` (`Evented`, a `recv` in flight), passes on every path `weir explore` runs, all of
/// them: wherever the cancel lands, every task ends, no value, notification or
/// permit is lost or taken twice, and no second holder enters a one-permit semaphore. The least
/// path count says the race was explored (a `Search(1)` world runs few).
fn scope_cancel_tests_explore_to_a_pass() {
    let cases = [
        (
            "pool_scope_cancel",
            "a_task_parked_on_a_key_is_cancelled",
            150,
        ),
        ("pool_scope_cancel", "a_sleeping_task_is_cancelled", 35),
        (
            "pool_scope_cancel",
            "a_task_in_recv_is_cancelled_and_the_value_kept",
            100,
        ),
        (
            "pool_scope_cancel",
            "a_cancelled_semaphore_waiter_admits_no_second_holder",
            250,
        ),
        (
            "pool_scope_cancel",
            "a_task_finishing_as_it_is_cancelled_ends",
            25,
        ),
        ("pool_scope_cancel", "a_sibling_cancels_the_scope", 120),
        (
            "pool_scope_cancel",
            "a_nested_scope_waiting_in_its_body_is_cancelled",
            400,
        ),
        (
            "pool_scope_cancel",
            "a_nested_scope_waiting_at_its_exit_is_cancelled",
            300,
        ),
        (
            "pool_scope_cancel",
            "race_takes_the_first_and_cancels_the_rest",
            240,
        ),
        (
            "pool_scope_cancel",
            "race_within_takes_a_value_set_in_time",
            120,
        ),
        (
            "pool_scope_cancel",
            "race_within_answers_none_past_its_deadline",
            200,
        ),
        (
            "pool_scope_cancel",
            "a_task_stopped_then_cancelled_is_cancelled",
            150,
        ),
        (
            "pool_scope_cancel",
            "a_task_cancelled_then_stopped_is_cancelled",
            150,
        ),
        (
            "pool_scope_cancel",
            "a_cancelled_notify_waiter_leaves_the_next_notification_to_the_other",
            700,
        ),
        ("sim_scope_cancel", "a_task_parked_on_a_key_is_cancelled", 1),
        (
            "sim_scope_cancel",
            "a_sleeping_task_is_cancelled_before_its_time",
            1,
        ),
        ("sim_scope_cancel", "a_sibling_cancels_the_scope", 1),
        (
            "sim_scope_cancel",
            "a_nested_scope_waiting_in_its_body_is_cancelled",
            1,
        ),
        (
            "sim_scope_cancel",
            "a_nested_scope_waiting_at_its_exit_is_cancelled",
            1,
        ),
        (
            "sim_scope_cancel",
            "race_takes_the_first_and_cancels_the_rest",
            1,
        ),
        (
            "sim_scope_cancel",
            "a_task_stopped_then_cancelled_is_cancelled",
            0,
        ),
        (
            "sim_scope_cancel",
            "a_task_cancelled_then_stopped_is_cancelled",
            0,
        ),
        (
            "sim_scope_cancel",
            "race_within_answers_within_one_slice",
            1,
        ),
        (
            "sim_scope_cancel",
            "race_within_answers_none_at_its_deadline",
            0,
        ),
        ("sim_net_scope_cancel", "a_task_in_recv_is_cancelled", 1),
        (
            "sim_net_scope_cancel",
            "a_recv_completing_as_it_is_cancelled_keeps_its_bytes",
            1,
        ),
        ("net_scope_cancel", "main", 1000),
    ];
    let fails: Vec<String> = common::par_map(&cases, |&(file, test, least)| {
        let path = format!("tests/std/{file}.weir");
        let src = std::fs::read_to_string(Path::new(ROOT).join(&path)).expect("read program");
        let an = Analysis::load(&path, &src, &FsLoader, Default::default());
        let Some(idx) = an.accepted() else {
            return Some(format!("{path}: rejected"));
        };
        let ex = interp::explore(
            &idx,
            test,
            Limits::default(),
            ExploreBudget::paths(4096),
            Reduction::None,
            None,
        );
        let got: Vec<String> = (ex.outcomes.iter()).map(|(o, ..)| o.to_string()).collect();
        let pass = got.len() == 1 && got[0].starts_with("value");
        (!(ex.exhaustive() && ex.inconclusive == 0 && pass && ex.paths > least))
            .then(|| format!("{file} {test}: {} paths, outcomes {got:?}", ex.paths))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// What one case checks: one of the suite's checks over std or its programs as a whole, or one
/// module or program under one check.
enum Check<'p> {
    /// A check over the whole, which panics on a failure.
    Whole(fn()),
    Interface(&'p str),
    Library(&'p str),
    Conform(&'p StdProgram),
    Footer(&'p StdProgram),
    Doc(&'p StdDoc),
    Timed(&'static Timed),
    Searched(&'static Searched),
}

struct Case<'p> {
    name: String,
    check: Check<'p>,
}

/// The checks over the whole, by name.
const WHOLE: [(&str, fn()); 28] = [
    ("std_items_have_doc_comments", std_items_have_doc_comments),
    (
        "std_search_index_lands_on_its_pages",
        std_search_index_lands_on_its_pages,
    ),
    ("table_lists_every_std_file", table_lists_every_std_file),
    (
        "self_hosted_modules_are_std_s",
        self_hosted_modules_are_std_s,
    ),
    ("std_modules_load_from_core_w", std_modules_load_from_core_w),
    (
        "std_const_fns_run_only_their_own_module",
        std_const_fns_run_only_their_own_module,
    ),
    (
        "std_prelude_items_are_in_their_ifaces",
        std_prelude_items_are_in_their_ifaces,
    ),
    ("num_module_is_generated", num_module_is_generated),
    ("builtin_methods_are_declared", builtin_methods_are_declared),
    (
        "record_layouts_match_the_device",
        record_layouts_match_the_device,
    ),
    (
        "world_programs_explore_one_outcome",
        world_programs_explore_one_outcome,
    ),
    (
        "decoders_survive_searched_corruption",
        decoders_survive_searched_corruption,
    ),
    ("storage_bugs_found_by_search", storage_bugs_found_by_search),
    (
        "searched_crash_finds_what_network_faults_cannot",
        searched_crash_finds_what_network_faults_cannot,
    ),
    (
        "searched_preemption_finds_a_lost_wakeup",
        searched_preemption_finds_a_lost_wakeup,
    ),
    (
        "searched_pause_finds_a_lost_update",
        searched_pause_finds_a_lost_update,
    ),
    (
        "net_world_runs_what_it_chose_not_what_a_cancel_readied",
        net_world_runs_what_it_chose_not_what_a_cancel_readied,
    ),
    (
        "net_world_heals_a_cut_one_op_a_round",
        net_world_heals_a_cut_one_op_a_round,
    ),
    (
        "stopping_programs_explore_one_outcome",
        stopping_programs_explore_one_outcome,
    ),
    (
        "scope_programs_explore_one_outcome",
        scope_programs_explore_one_outcome,
    ),
    (
        "channel_program_explores_one_outcome",
        channel_program_explores_one_outcome,
    ),
    (
        "watch_program_explores_one_outcome",
        watch_program_explores_one_outcome,
    ),
    (
        "join_programs_explore_one_outcome",
        join_programs_explore_one_outcome,
    ),
    (
        "task_primitive_programs_explore_one_outcome",
        task_primitive_programs_explore_one_outcome,
    ),
    (
        "lockfree_program_explores_one_outcome",
        lockfree_program_explores_one_outcome,
    ),
    (
        "ring_looks_again_at_a_moved_place",
        ring_looks_again_at_a_moved_place,
    ),
    (
        "notify_cancel_tests_explore_to_a_pass",
        notify_cancel_tests_explore_to_a_pass,
    ),
    (
        "scope_cancel_tests_explore_to_a_pass",
        scope_cancel_tests_explore_to_a_pass,
    ),
];

/// Every case, the costliest kinds first so the workers finish together.
fn cases<'p>(
    modules: &'p [String],
    programs: &'p [StdProgram],
    docs: &'p [StdDoc],
) -> Vec<Case<'p>> {
    let case = |name: String, check| Case { name, check };
    let mut cases: Vec<Case> = (SEARCHED_WORLDS.iter())
        .map(|s| case(format!("{} (history)", s.path), Check::Searched(s)))
        .collect();
    for t in &TIMED_WAITS {
        cases.push(case(format!("{} (outcomes)", t.path), Check::Timed(t)));
    }
    for m in modules {
        cases.push(case(format!("{m} (interface)"), Check::Interface(m)));
        cases.push(case(format!("{m} (library)"), Check::Library(m)));
    }
    for p in programs {
        cases.push(case(format!("{} (conform)", p.0), Check::Conform(p)));
        cases.push(case(format!("{} (footer)", p.0), Check::Footer(p)));
    }
    for d in docs {
        cases.push(case(format!("{}:{} (doc)", d.0, d.1.line), Check::Doc(d)));
    }
    cases.extend((WHOLE.iter()).map(|&(name, f)| case(name.to_string(), Check::Whole(f))));
    cases
}

fn run(check: &Check) -> Result<(), String> {
    match check {
        Check::Whole(f) => {
            f();
            Ok(())
        }
        Check::Interface(m) => interface_is_exact(m),
        Check::Library(m) => checks_as_a_library(m),
        Check::Conform(p) => conforms(p),
        Check::Footer(p) => prints_its_footer(p),
        Check::Doc(d) => doc_test_passes(d),
        Check::Timed(t) => explores_its_timed_outcomes(t),
        Check::Searched(s) => explores_every_history(s),
    }
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    std::env::set_current_dir(ROOT).expect("the manifest's directory");
    let (modules, programs) = (modules(), programs());
    let docs = doc_tests(&modules);
    let mut cases = cases(&modules, &programs, &docs);
    cases.retain(|c| sel.selects(&c.name));
    if sel.listed(cases.iter().map(|c| c.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let unblessed = None::<fn(&Case) -> _>;
    let (pass, fail) = common::run_cases(&cases, |c| &c.name, unblessed, |c| run(&c.check));
    println!("\nstd: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
