//! Std lowered once, as a value (surface.md §11 "Std lowered once"), against its trivial
//! reference, std's files lowered first as a set of their own in the program's environment
//! (`surface::StdLowering::First`): one case per load of every program of tests/std,
//! tests/surface, examples/ and the documents' ` ```weir ` blocks, loaded with all of std as a
//! language server and `weir query` load it (std read as headers), for tests/std also as
//! `weir doc` does (std's bodies) and for examples/pkg's package files also as libraries. Each
//! elaborates over the base this process keeps to what the reference makes, byte for byte:
//! `weir elaborate`'s text, the program's own items, a digest of every item outside
//! tests/surface, the surface warnings and, read as headers, the check's diagnostics. Every base
//! is held until the run ends, so a program is lowered over a base earlier ones were lowered
//! over, and one seeing anything of another fails here.
//!
//! Env: `WEIR_STD_BASE_N=<n>` runs a fixed sample of `n` loads spread evenly over the sorted
//! list (`just quick` runs 20); every load otherwise (`just check`, `just land`).

mod common;

use std::fmt::Write as _;
use std::hash::Hasher as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;

use weir::Analysis;
use weir::package::FsLoader;
use weir::surface::lower::KeptBase;
use weir::surface::{LoadOptions, Partial, StdLoad};
use weir::syntax::{FileId, Prefix, Program};

/// How a load reads its program.
#[derive(Clone, Copy, Debug)]
enum Read {
    /// Std read as headers: the language server's and `weir query`'s load.
    Headers,
    /// Std's bodies: `weir doc`'s load.
    Bodies,
    /// Std read as headers, the program checked as a library.
    Library,
}

struct Load {
    name: String,
    path: PathBuf,
    src: String,
    read: Read,
}

/// The `.weir` files under `dir`, and the ` ```weir ` blocks of the documents written as one
/// file each.
fn programs(dir: &Path, out: &mut Vec<(PathBuf, String)>) {
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        let p = e.path();
        if p.is_dir() {
            programs(&p, out);
        } else if p.extension().is_some_and(|x| x == "weir") {
            let src = std::fs::read_to_string(&p).expect("readable");
            out.push((p, src));
        } else if p.extension().is_some_and(|x| x == "md") {
            let text = std::fs::read_to_string(&p).expect("readable");
            for (k, block) in text.split("\n```weir\n").skip(1).enumerate() {
                let src = block.split("\n```").next().unwrap_or_default();
                out.push((p.with_extension(format!("{k}.weir")), format!("{src}\n")));
            }
        }
    }
}

/// A digest of `prog` whole: every item, std's too, as `Debug` writes it.
fn digest(prog: &Program) -> u64 {
    struct Hashing(std::collections::hash_map::DefaultHasher);
    impl std::fmt::Write for Hashing {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            self.0.write(s.as_bytes());
            Ok(())
        }
    }
    let mut h = Hashing(Default::default());
    write!(h, "{prog:?}").expect("formats");
    h.0.finish()
}

/// What `an`, an elaboration loading all of std read with `opts`, makes: its printed program
/// and the program's own items, a digest of the whole when `whole`, its surface warnings, and,
/// when std is read as headers, its check's diagnostics; or its failure.
fn elaborated(an: &Analysis, opts: LoadOptions, whole: bool) -> String {
    let warnings = an.elaboration().map(|e| format!("{:?}", e.warnings));
    // The names messages show, std's generated and renamed ones among them.
    let names = (an.elaboration().and_then(|e| e.names.as_ref())).map(|n| {
        let renamed: std::collections::BTreeSet<(String, String)> = n.renamed().collect();
        format!("{renamed:?} {:?}", n.exposure())
    });
    let prog = match an.program() {
        Ok(p) => p,
        Err(e) => return format!("{e:?}\n{warnings:?}"),
    };
    let own = (prog.items())
        .filter(|i| i.span().file != FileId::Prelude && i.span().file.embedded().is_none())
        .map(|i| format!("{i:?}\n"))
        .collect::<String>();
    let lengths = Prefix::of(prog);
    let digest = whole.then(|| digest(prog));
    let diags = (opts.headers).then(|| an.report().map(|r| format!("{:?}", r.diags)));
    let text = weir::print::program(prog);
    format!(
        "{text}\n{own}\n{lengths:?} {} {digest:?}\n{warnings:?}\n{diags:?}\n{names:?}",
        prog.items.len()
    )
}

/// Every base a load was lowered over, held until the run ends.
static HELD: Mutex<Vec<KeptBase>> = Mutex::new(Vec::new());

/// The load's elaboration over the kept base against its reference: the first differing line.
fn run(load: &Load) -> Result<(), String> {
    let opts = LoadOptions {
        headers: !matches!(load.read, Read::Bodies),
        library: matches!(load.read, Read::Library),
        imports: false,
        std: StdLoad::Whole,
        partial: Partial::Kept,
        blessing: false,
    };
    let whole = !load.path.starts_with("tests/surface");
    let shown = load.path.to_string_lossy();
    let reference = Analysis::load_std_first(&shown, &load.src, &FsLoader, opts);
    let reference = elaborated(&reference, opts, whole);
    let an = Analysis::load(&shown, &load.src, &FsLoader, opts);
    let over = elaborated(&an, opts, whole);
    let held = an.elaboration().and_then(|e| e.std_base()).cloned();
    // A program lowered over a base keeps it, so the next analysis of its process finds it.
    if an.program().is_ok() && held.is_none() {
        return Err("elaborated over std's base without holding it".to_string());
    }
    HELD.lock().expect("unpoisoned").extend(held);
    let mut lines = reference.lines().zip(over.lines()).enumerate();
    let (k, (r, o)) = match lines.find(|(_, (r, o))| r != o) {
        Some(d) => d,
        None if reference.len() == over.len() => return Ok(()),
        None => (
            reference.lines().count().min(over.lines().count()),
            ("", ""),
        ),
    };
    let cut = |s: &str| s.chars().take(300).collect::<String>();
    Err(format!(
        "line {}:\n  reference: {}\n  over:      {}",
        k + 1,
        cut(r),
        cut(o)
    ))
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    std::env::set_current_dir(root).expect("the manifest's directory");
    let mut paths = Vec::new();
    for dir in ["tests/std", "tests/surface", "examples", "docs"] {
        programs(Path::new(dir), &mut paths);
    }
    paths.sort_by(|a, b| a.0.cmp(&b.0));
    let mut loads: Vec<Load> = Vec::new();
    for (path, src) in paths {
        let reads = [
            (true, Read::Headers),
            (path.starts_with("tests/std"), Read::Bodies),
            (path.starts_with("examples/pkg"), Read::Library),
        ];
        for (_, read) in reads.into_iter().filter(|(on, _)| *on) {
            let name = format!("{} ({read:?})", path.display());
            let (path, src) = (path.clone(), src.clone());
            loads.push(Load {
                name,
                path,
                src,
                read,
            });
        }
    }
    let all = loads.len();
    if let Some(n) = common::env_num("WEIR_STD_BASE_N").map(|n| n as usize) {
        let n = n.clamp(1, all);
        let mut k = 0;
        loads.retain(|_| {
            k += 1;
            (k - 1) * n % all < n
        });
    }
    loads.retain(|l| sel.selects(&l.name));
    if sel.listed(loads.iter().map(|l| l.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let mut fail = 0;
    if all < 2000 {
        println!("FAIL loads: {all}, fewer than the corpus has");
        fail += 1;
    }
    // Nothing to bless: a load compares two elaborations.
    let unblessed = None::<fn(&Load) -> _>;
    let (pass, failed) = common::run_cases(&loads, |l| &l.name, unblessed, run);
    fail += failed;
    println!("std_base: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
