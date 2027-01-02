//! Demand-driven lowering of std against its trivial reference, lowering it all (decision
//! 11040): every tests/std program, example and tests/surface accept case, loaded as `weir
//! check` loads it (std read as headers) and as `weir run`, `build`, `test` and `explore` do
//! (std's bodies, a wider reach), each with every item of the std modules it names and on
//! demand. The program on demand is the whole one cut: the same verdict and printed interfaces,
//! each std item it holds is the whole program's, printed alike, and it holds every std unit the
//! whole program's check instantiates, so an under-approximation fails here. Its std bodies
//! beyond those units, the reach's over-approximation, are counted and printed.
//!
//! Each std module is also loaded by a program that names it and nothing else, `std::m (named
//! alone)`: a module that calls a method of `Option` with no `use option::{};` of its own elaborates
//! only where the program happens to name one too.
//!
//! One case per load, `<path> (headers)` or `<path> (bodies)`, run one per worker. Under
//! `WEIR_STD_DEMAND_SINCE=<rev>`, as `just land` sets it to the commit it lands on, only the loads
//! naming a std module changed since (`moved`).

mod common;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Debug;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};

use weir::Analysis;
use weir::check::UnitName;
use weir::package::FsLoader;
use weir::print::item_text;
use weir::surface::{LoadOptions, Partial, StdLoad};
use weir::syntax::{ItemRef, Program, Ty};

struct Load {
    name: String,
    path: PathBuf,
    /// Its text, where no file holds it.
    text: Option<String>,
    /// Std read as headers, as `weir check` reads it; its bodies otherwise.
    headers: bool,
}

/// The `.weir` files under `dir`.
fn programs(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        let p = e.path();
        match p.is_dir() {
            true => programs(&p, out),
            false if p.extension().is_some_and(|x| x == "weir") => out.push(p),
            false => {}
        }
    }
}

/// The std modules whose text differs from `rev`'s, as a program names them (`std::a::b`).
fn moved(rev: &str) -> Vec<String> {
    let out = Command::new("git")
        .args(["diff", "--name-only", rev, "--", "std/*.weir"])
        .output()
        .expect("run git");
    assert!(out.status.success(), "git diff {rev}: {out:?}");
    let files = String::from_utf8(out.stdout).expect("UTF-8 from git");
    (files.lines())
        .map(|f| f.trim_end_matches(".weir").replace('/', "::"))
        .collect()
}

/// Whether the program at `path` names one of `modules`, or a module below it.
fn names(path: &Path, modules: &[String]) -> bool {
    let text = std::fs::read_to_string(path).expect("a program");
    modules.iter().any(|m| {
        (text.match_indices(m.as_str())).any(|(i, _)| {
            !text[i + m.len()..].starts_with(|c: char| c == '_' || c.is_ascii_alphanumeric())
        })
    })
}

/// `Err` naming `what` when the whole program's `w` and the one on demand's `d` differ.
fn same<T: PartialEq + Debug>(w: T, d: T, what: &str) -> Result<(), String> {
    match w == d {
        true => Ok(()),
        false => Err(format!("{what}:\n  whole:     {w:?}\n  on demand: {d:?}")),
    }
}

/// A `canon` declares no name, and one handler may serve several: it is its text.
fn key(i: ItemRef) -> String {
    match i {
        ItemRef::Canon(_) => item_text(i),
        i => i.name().expect("a named item").to_string(),
    }
}

/// The load on demand against the whole one: what demand lowered of std beyond the check's
/// units, and its std bodies.
fn cut(load: &Load) -> Result<(usize, usize), String> {
    let shown = load.path.to_string_lossy();
    let src = match &load.text {
        Some(t) => t.clone(),
        None => std::fs::read_to_string(&load.path).map_err(|e| e.to_string())?,
    };
    let analysis = |std| {
        let opts = LoadOptions {
            headers: load.headers,
            library: false,
            imports: false,
            std,
            partial: Partial::Dropped,
            blessing: false,
        };
        Analysis::load(&shown, &src, &FsLoader, opts)
    };
    let (whole, demand) = (analysis(StdLoad::Named), analysis(StdLoad::Reached));
    let (w, d) = match (whole.program(), demand.program()) {
        (Ok(w), Ok(d)) => (w, d),
        (w, d) => {
            let failure = |r: Result<&Program, _>| r.err().map(|e| format!("{e:?}"));
            return same(failure(w), failure(d), "elaboration").map(|()| (0, 0));
        }
    };
    let (wr, dr) = (
        whole.report().expect("checked"),
        demand.report().expect("checked"),
    );
    same(
        format!("{:?}", wr.diags),
        format!("{:?}", dr.diags),
        "verdict",
    )?;
    // In an order the program alone decides, whatever order its items were lowered in.
    same(
        weir::query::interfaces(&whole).ok(),
        weir::query::interfaces(&demand).ok(),
        "printed interfaces",
    )?;
    let std_item = |p: &Program, i: ItemRef| p.std_files.contains(&i.span().file);
    // Printed only where demand holds the key: no other whole item is compared.
    let whole_items: HashMap<String, ItemRef> = (w.items())
        .filter(|&i| std_item(w, i))
        .map(|i| (key(i), i))
        .collect();
    let mut bodies = 0;
    for i in d.items().filter(|&i| std_item(d, i)) {
        let k = key(i);
        if whole_items.get(&k).map(|&w| item_text(w)) != Some(item_text(i)) {
            return Err(format!("`{k}` on demand is not the whole program's"));
        }
        // A code unit's: a function's with a body (not a header's), a handler's, drop glue, a
        // `const`'s, an extern's.
        bodies += usize::from(match i {
            ItemRef::Fn(f) => !f.body.stmts.is_empty() || f.body.tail.is_some(),
            ItemRef::Struct(s) => s.drop.is_some(),
            ItemRef::Handler(_) | ItemRef::Const(_) | ItemRef::Extern(_) => true,
            ItemRef::Effect(_) | ItemRef::Limit(_) | ItemRef::Enum(_) | ItemRef::Canon(_) => false,
        });
    }
    let demand_names: HashSet<String> = d.items().map(key).collect();
    let mut checked = 0;
    for (u, _) in &wr.summaries {
        let (UnitName::Fn(n)
        | UnitName::Extern(n)
        | UnitName::Handler(n)
        | UnitName::Drop(n)
        | UnitName::Const(n)) = u;
        if whole_items.contains_key(n) {
            checked += 1;
            if !demand_names.contains(n) {
                return Err(format!(
                    "`{n}`, which the whole program's check instantiates, is left out"
                ));
            }
        }
    }
    // A kept trait keeps every `canon` of it: none is ever found by elimination, and the one a
    // `canon` use resolves to (S-Coherence: at most one applies) is the whole program's.
    // But a `copy` type's `Clone`, no impl's, is in either program where its type is (surface.md
    // §10), and the whole one holds more types.
    let kept_effects: HashSet<&str> = d.effects.iter().map(|e| e.name.as_str()).collect();
    // A kept effect is a trait effect, with the bound handler a `canon` installation of it is
    // checked as, exactly when it is one in the whole program (`Unreached::traits`).
    let bounds = |p: &Program| -> BTreeSet<String> {
        (p.canon_bounds.iter())
            .filter(|h| kept_effects.contains(h.effect.as_str()))
            .map(|h| item_text(ItemRef::Handler(h)))
            .collect()
    };
    same(bounds(w), bounds(d), "trait effects")?;
    let copied = |c: &weir::syntax::CanonDecl| {
        c.handler == "CopyClone__std__clone" && matches!(c.effect_args[0].0, Ty::Named(..))
    };
    let kept =
        |c: &&weir::syntax::CanonDecl| kept_effects.contains(c.effect.as_str()) && !copied(c);
    for c in w.canons.iter().filter(kept) {
        let k = key(ItemRef::Canon(c));
        if !demand_names.contains(&k) {
            return Err(format!("`{k}` is left out"));
        }
    }
    Ok((bodies.saturating_sub(checked), bodies))
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    std::env::set_current_dir(env!("CARGO_MANIFEST_DIR")).expect("the manifest's directory");
    let mut paths = Vec::new();
    for dir in ["tests/std", "examples", "tests/surface/accept"] {
        programs(Path::new(dir), &mut paths);
    }
    paths.sort();
    let mut modules = Vec::new();
    programs(Path::new("std"), &mut modules);
    let mut modules: Vec<String> = (modules.iter())
        .map(|p| p.with_extension("").to_string_lossy().replace('/', "::"))
        .filter(|m| m != "std::prelude")
        .collect();
    modules.sort();
    if let Ok(rev) = std::env::var("WEIR_STD_DEMAND_SINCE") {
        let moved = moved(&rev);
        paths.retain(|p| names(p, &moved));
        modules.retain(|m| moved.contains(m));
        println!("std_demand: {} programs name {moved:?}", paths.len());
        if paths.is_empty() && modules.is_empty() {
            return ExitCode::SUCCESS;
        }
    }
    let alone = modules.into_iter().map(|m| Load {
        name: format!("{m} (named alone)"),
        path: PathBuf::from("alone.weir"),
        text: Some(format!("use {m};\nfn main() -> Int {{ 0 }}\n")),
        headers: false,
    });
    let loads: Vec<Load> = (paths.into_iter())
        .flat_map(|path| {
            [true, false].map(|headers| Load {
                name: format!(
                    "{} ({})",
                    path.display(),
                    if headers { "headers" } else { "bodies" }
                ),
                path: path.clone(),
                text: None,
                headers,
            })
        })
        .chain(alone)
        .filter(|l| sel.selects(&l.name))
        .collect();
    if sel.listed(loads.iter().map(|l| l.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    if loads.is_empty() && !sel.narrowed() {
        println!("FAIL no programs in tests/std, examples or tests/surface/accept");
        return ExitCode::FAILURE;
    }
    let (beyond, bodies) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let unblessed = None::<fn(&Load) -> _>;
    let (pass, fail) = common::run_cases(
        &loads,
        |l| &l.name,
        unblessed,
        |l| {
            let (b, n) = cut(l)?;
            beyond.fetch_add(b, Ordering::Relaxed);
            bodies.fetch_add(n, Ordering::Relaxed);
            Ok(())
        },
    );
    println!(
        "std_demand: {} std items with a body lowered on demand, {} of them beyond the units the \
         whole program's check instantiates",
        bodies.into_inner(),
        beyond.into_inner()
    );
    println!("std_demand: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
