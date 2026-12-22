//! The native backend written in Weir (`selfhost/compile.weir`, docs/research/selfhost-native.md)
//! against `weir build`: over every accept case and every example it either refuses the program or
//! compiles it to one that prints the same, ends the same and exits the same.
//!
//! A refusal is counted, never a failure, so the count of programs compiled is pinned: it may only
//! rise, and raising it is part of the change that adds what they use. Every program compiled has
//! passed the backend's own check of its mid-level code.
//!
//! The `stage_` tests compile the self-hosted programs themselves: the lexer, the round trip and
//! the backend. As tests/selfhost.rs, off every landing's path: `just background` runs it.

mod common;
#[allow(dead_code)] // generate.rs lints the generator
mod generator;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, Mutex, Weak};
use std::time::Duration;

use common::{OutputWithin, Scratch, par_map};
use generator::io::generate_io;
use generator::{SplitMix, generate};
use weir::Analysis;
use weir::native::{self, BuildOpts, EmitOpts, OptLevel, compile_llvm};

/// How many of `programs` the backend compiles.
const COMPILED: usize = 1834;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn weir(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(args)
        .output()
        .expect("run weir")
}

fn utf8(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// `selfhost/compile.weir`, built by `weir build` at `-O0`: optimising it costs clang 50 CPU-s, and
/// it compiles every program of this suite in 5.
struct Backend {
    exe: PathBuf,
    /// Where `exe` is, removed with it.
    _dir: Scratch,
}

/// The backend, built once for the tests running at the same time.
fn backend() -> Arc<Backend> {
    static BUILT: Mutex<Weak<Backend>> = Mutex::new(Weak::new());
    let mut built = BUILT.lock().expect("no build panicked");
    if let Some(b) = built.upgrade() {
        return b;
    }
    let dir = Scratch::new("selfhost-native-exe");
    let exe = dir.join("compile");
    let out = weir(&["build", "selfhost/compile.weir", "-o", utf8(&exe)]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "selfhost/compile.weir: {err}");
    let b = Arc::new(Backend { exe, _dir: dir });
    *built = Arc::downgrade(&b);
    b
}

/// What a run of a compiled program did.
#[derive(PartialEq, Debug)]
struct Ran {
    /// What it printed under the runtime's `--report`, its outcome and its trace. The slice keeps
    /// no source positions, so a halt's ` at <site>` is cut.
    said: String,
    code: Option<i32>,
    /// `<allocations> <blocks never freed>` of the root's heap: a drop in a wrong region shows as
    /// a block, a wrong or missing glue as either.
    heap: String,
}

/// How long a run may take, and the kilobytes it may map: a generated program may loop for ever
/// where its coins say so, tracing at every turn.
const RUN_LIMIT: Duration = Duration::from_secs(5);
const RUN_MEMORY: &str = "4194304";

/// Runs program `which` of the batch `exe`, its `coin()`s answering as `coins` says
/// (`WEIR_RT=--coins`), on the simulated device, so that it finds nothing an earlier run left;
/// `None` when a limit ended it.
fn ran(exe: &Path, which: &str, coins: &str) -> Option<Ran> {
    let counts = exe.with_extension("heap");
    let _ = std::fs::remove_file(&counts);
    let coins = match coins {
        "" => String::new(),
        c => format!("--coins {c} "),
    };
    let rt = format!("--report {coins}--alloc-count-file {}", utf8(&counts));
    let out = Command::new("sh")
        .args(["-c", &format!("ulimit -v {RUN_MEMORY}; exec \"$0\"")])
        .arg(exe)
        .current_dir(exe.parent().expect("it is in a directory"))
        .env("WEIR_RT", rt)
        .env("WEIR_DEVICE", "sim")
        .env(PROGRAM, which)
        .output_within(RUN_LIMIT);
    let out = match out {
        Err(e) if e.kind() == std::io::ErrorKind::TimedOut => return None,
        out => out.expect("run a compiled program"),
    };
    out.status.code()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let lines = text.lines().map(|l| match l.rsplit_once("\" at ") {
        Some((said, _)) if l.starts_with("outcome: halt ") => format!("{said}\""),
        _ => l.to_string(),
    });
    Some(Ran {
        said: lines.collect::<Vec<_>>().join("\n"),
        code: out.status.code(),
        heap: std::fs::read_to_string(&counts).unwrap_or_default(),
    })
}

/// What the backend made of a program.
enum Verdict {
    /// Compiled, and the binary did what `weir build`'s does.
    Same,
    /// Refused, or a file the front end does not parse yet: what it said.
    Refused(String),
    Wrong(String),
    /// A program the checker rejects, which the backend is never given.
    Rejected,
    /// `weir build`'s binary ends under none of `COINS`.
    Endless,
}

/// The IR the backend `exe` makes of the Core W file `file` of directory `dir`, its mid-level code
/// checked; or its verdict, of the program `name`.
fn emitted(exe: &Path, name: &str, dir: &Path, file: &str) -> Result<String, Verdict> {
    let out = Command::new(exe)
        .current_dir(dir)
        .args(["--check", file])
        .output()
        .expect("run the backend");
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    match out.status.code() {
        Some(0) => Ok(String::from_utf8(out.stdout).expect("the IR is UTF-8")),
        Some(1 | 2) => Err(Verdict::Refused(said)),
        code => {
            let why = format!("{name}: the backend ended {code:?}: {said}");
            Err(Verdict::Wrong(why))
        }
    }
}

/// Programs linked into one binary, since a link costs as much as compiling both sides of a small
/// program: its `main` runs the one `PROGRAM` names, `m<k>` the backend's of program `k` and
/// `t<k>` `weir build`'s.
const PROGRAM: &str = "WEIR_TEST_PROGRAM";
const BATCH: usize = 32;

/// `<clang> <args>` in `dir`; its stderr when it fails.
fn clang(dir: &Path, args: &[&str]) -> Result<(), String> {
    let out = (Command::new(native::clang())
        .current_dir(dir)
        .args(args)
        .output())
    .expect("clang");
    let err = String::from_utf8_lossy(&out.stderr);
    out.status.success().then_some(()).ok_or(err.into_owned())
}

/// The runtime's objects, in `dir`.
fn runtime(dir: &Path) {
    for (name, text) in [
        ("rt.c", native::RT_C),
        ("rt_dev.c", native::RT_DEV_C),
        ("rt_dev.h", native::RT_DEV_H),
    ] {
        std::fs::write(dir.join(name), text).expect("write the runtime");
    }
    clang(dir, &["-O1", "-w", "-pthread", "-c", "rt.c", "rt_dev.c"]).expect("the runtime");
}

/// `ir` as the object `<sym>.o` of `dir`, its `main` renamed `sym`.
fn object(dir: &Path, sym: &str, ir: &str) -> Result<(), String> {
    let main = "define i32 @main(";
    assert_eq!(ir.matches(main).count(), 1, "one C `main`");
    let file = format!("{sym}.ll");
    let text = ir.replace(main, &format!("define i32 @{sym}("));
    std::fs::write(dir.join(&file), text).expect("write the IR");
    clang(dir, &["-O0", "-Wno-override-module", "-c", &file])
}

/// A program both backends compile.
struct Program {
    name: String,
    /// The file and its text, which `weir build` reads.
    path: String,
    src: String,
    /// The Core W of it and of all it imports, which the backend reads: it takes one text.
    core: String,
}

impl Program {
    /// The program `src` of the file `path`; `None` when it has no `main` or does not parse.
    fn load(name: String, path: String, src: String) -> Option<Program> {
        let core = if path.ends_with(".w") && !src.lines().any(|l| l.starts_with("use ")) {
            src.clone()
        } else {
            let opts = weir::cli::Command::Elaborate.load_options(false);
            let an = Analysis::load(&path, &src, &weir::package::FsLoader, opts);
            let mut prog = an.program().ok()?.clone();
            prog.uses.clear();
            weir::print::program(&prog).to_string()
        };
        (core.contains("fn main[") || core.contains("fn main(")).then_some(Program {
            name,
            path,
            src,
            core,
        })
    }

    /// The program of the file `path` of the repository.
    fn file(path: &Path) -> Option<Program> {
        let src = std::fs::read_to_string(path).expect("read a program");
        let name = path.strip_prefix(root()).unwrap_or(path);
        Program::load(utf8(name).into(), utf8(path).into(), src)
    }
}

/// The IR `weir build` makes of `p`; `None` when the checker rejects it.
fn oracle(p: &Program) -> Option<Result<String, String>> {
    let opts = Default::default();
    let an = Analysis::load(&p.path, &p.src, &weir::package::FsLoader, opts);
    let checked = an.accepted()?;
    let ir = native::emit_llvm(&checked, EmitOpts::new(an.sources()));
    Some(ir.map(|e| e.ir).map_err(|o| format!("{o:?}")))
}

/// Compares, for each of `programs` and the IR the backend made of it, the backend's binary with
/// `weir build`'s; `rt` holds the runtime's objects.
fn compared(rt: &Path, programs: &[(&Program, &String)]) -> Vec<Verdict> {
    let dir = Scratch::new("selfhost-native");
    let mut objects = Vec::new();
    let mut verdicts: Vec<Option<Verdict>> = Vec::new();
    for (k, (p, ir)) in programs.iter().enumerate() {
        let want = match oracle(p) {
            None => {
                verdicts.push(Some(Verdict::Rejected));
                continue;
            }
            Some(Err(e)) => Err(format!("only the backend compiles it: {e}")),
            Some(Ok(want)) => object(dir.path(), &format!("t{k}"), &want),
        };
        let got = object(dir.path(), &format!("m{k}"), ir);
        let got = got.map_err(|e| format!("clang refuses the IR: {e}"));
        verdicts.push(
            want.and(got)
                .err()
                .map(|e| Verdict::Wrong(format!("{}: {e}", p.name))),
        );
        if verdicts[k].is_none() {
            objects.push(k);
        }
    }
    let mut c = String::from("#include <stdlib.h>\n#include <string.h>\n");
    let mut pick = String::new();
    let mut args = vec![
        "-pthread".to_string(),
        "pick.c".into(),
        "-o".into(),
        "all".into(),
    ];
    for sym in objects
        .iter()
        .flat_map(|k| [format!("m{k}"), format!("t{k}")])
    {
        _ = writeln!(c, "int {sym}(int, char **);");
        _ = writeln!(pick, "    if (!strcmp(p, \"{sym}\")) return {sym}(n, a);");
        args.push(format!("{sym}.o"));
    }
    _ = write!(
        c,
        "int main(int n, char **a) {{\n    const char *p = getenv(\"{PROGRAM}\");\n{pick}    abort();\n}}\n"
    );
    std::fs::write(dir.join("pick.c"), c).expect("write the batch's main");
    args.extend(["rt.o", "rt_dev.o"].map(|o| utf8(&rt.join(o)).to_string()));
    args.push("-lm".into());
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    clang(dir.path(), &args).expect("link a batch");
    let exe = dir.join("all");
    (verdicts.into_iter().enumerate())
        .map(|(k, v)| v.unwrap_or_else(|| agree(&exe, k, programs[k].0)))
        .collect()
}

/// The answers the programs with a choice run under: the indices of the `true` ones.
const COINS: [&str; 5] = ["", "0", "1", "0,1", "0,1,2,3,4,5,6,7"];

/// Whether both sides of program `k` of the batch `exe` do the same, whatever its coins.
fn agree(exe: &Path, k: usize, p: &Program) -> Verdict {
    let chooses = p.core.contains("coin()") || p.core.contains("choice(");
    let mut ended = false;
    for coins in &COINS[..if chooses { COINS.len() } else { 1 }] {
        let Some(want) = ran(exe, &format!("t{k}"), coins) else {
            continue;
        };
        ended = true;
        let at = format!("{} (coins {coins:?})", p.name);
        // Two runs that never started would agree.
        if !want.said.contains("outcome: ") || want.heap.is_empty() {
            return Verdict::Wrong(format!("{at}: `weir build`'s binary did not run: {want:?}"));
        }
        let got = ran(exe, &format!("m{k}"), coins);
        if got.as_ref() != Some(&want) {
            return Verdict::Wrong(format!("{at}: got {got:?}, `weir build` {want:?}"));
        }
    }
    match ended {
        true => Verdict::Same,
        false => Verdict::Endless,
    }
}

/// What the backend makes of each of `programs`, held against what `weir build` does.
fn judge(programs: &[Program]) -> Vec<Verdict> {
    let exe = backend();
    let mut verdicts = par_map(programs, |p| {
        let dir = Scratch::new("selfhost-native");
        std::fs::write(dir.join("p.w"), &p.core).expect("write the program");
        emitted(&exe.exe, &p.name, dir.path(), "p.w")
    });
    let compiled: Vec<usize> = (0..programs.len())
        .filter(|&i| verdicts[i].is_ok())
        .collect();
    let rt = Scratch::new("selfhost-native-rt");
    runtime(rt.path());
    let batches: Vec<&[usize]> = compiled.chunks(BATCH).collect();
    let judged = par_map(&batches, |batch| {
        let batch: Vec<_> = (batch.iter())
            .map(|&i| (&programs[i], verdicts[i].as_ref().ok().expect("IR")))
            .collect();
        compared(rt.path(), &batch)
    });
    for (&i, v) in compiled.iter().zip(judged.into_iter().flatten()) {
        verdicts[i] = Err(v);
    }
    (verdicts.into_iter())
        .map(|v| v.expect_err("every program is judged"))
        .collect()
}

/// Fails unless the backend compiles each of `programs`, as `weir build` does.
fn all_same(programs: &[Program]) {
    let bad: Vec<String> = (judge(programs).into_iter().zip(programs))
        .filter_map(|(v, p)| match v {
            Verdict::Same => None,
            Verdict::Refused(w) => Some(format!("{}: {w}", p.name)),
            Verdict::Wrong(w) => Some(w),
            Verdict::Rejected => Some(format!("{}: the checker rejects it", p.name)),
            Verdict::Endless => Some(format!("{}: it never ends", p.name)),
        })
        .collect();
    no_drift(&bad);
}

/// Fails when `wrong`, each a program and what is wrong with it, is not empty: each on a line
/// `DRIFT <program>: <what>`, which `just background`'s report quotes.
fn no_drift(wrong: &[String]) {
    for w in wrong {
        eprintln!("DRIFT {}", w.trim_end().replace('\n', " / "));
    }
    let n = wrong.len();
    assert!(n == 0, "{n} programs differ (the DRIFT lines above)");
}

/// Every accept case, and the Core W of every example with a `main`.
fn programs() -> Vec<PathBuf> {
    let mut files = common::case_files(root(), "tests/corpus/accept");
    files.extend(common::surface_example_files());
    files
}

/// How many of `programs` the backend compiles as `weir build` does, the ones it refuses, each
/// after what it said, and what is wrong with the others.
fn sorted(programs: &[Program]) -> (usize, Vec<String>, Vec<String>) {
    let (mut compiled, mut refused, mut wrong) = (0, Vec::new(), Vec::new());
    for (v, p) in judge(programs).into_iter().zip(programs) {
        match v {
            Verdict::Same => compiled += 1,
            Verdict::Refused(why) => refused.push(format!("{}\t{}", why.trim_end(), p.name)),
            Verdict::Wrong(w) => wrong.push(w),
            Verdict::Rejected | Verdict::Endless => {}
        }
    }
    (compiled, refused, wrong)
}

/// Writes what the refusals are for, sorted, to the file `WEIR_SELFHOST_REFUSALS` names: the
/// slice's work list.
fn write_refusals(mut refused: Vec<String>) {
    if let Ok(path) = std::env::var("WEIR_SELFHOST_REFUSALS") {
        refused.sort();
        std::fs::write(&path, refused.join("\n") + "\n").expect("write the refusals");
    }
}

#[test]
fn compiles_as_weir_build_or_refuses() {
    let programs = par_map(&programs(), |f| Program::file(f));
    let programs: Vec<Program> = programs.into_iter().flatten().collect();
    let (compiled, refused, wrong) = sorted(&programs);
    let of = compiled + refused.len();
    write_refusals(refused);
    no_drift(&wrong);
    assert_eq!(
        compiled, COMPILED,
        "programs compiled, of {of}: raise `COMPILED` when it rose, never lower it"
    );
}

/// The generated programs the backend compiles run as `weir build`'s: the full generator's and the
/// I/O mode's for seeds `WEIR_NATIVE_START` (default 0) onward, `WEIR_NATIVE_N` (default 200) of
/// them, as tests/native.rs's differential reads them. The floor keeps that from passing on
/// nothing.
#[test]
fn generated_programs_run_the_same() {
    let start = common::env_num("WEIR_NATIVE_START").unwrap_or(0);
    let n = common::env_num("WEIR_NATIVE_N").unwrap_or(200);
    let jobs: Vec<(bool, u64)> = [false, true]
        .into_iter()
        .flat_map(|io| (start..start + n).map(move |s| (io, s)))
        .collect();
    let programs = par_map(&jobs, |&(io, seed)| {
        let (kind, src) = match io {
            false => ("seed", generate(SplitMix::new(seed))),
            true => ("io seed", generate_io(SplitMix::new(seed))),
        };
        let accepted = Analysis::load("p.w", &src, &weir::package::FsLoader, Default::default())
            .accepted()
            .is_some();
        let name = format!("{kind} {seed}");
        (accepted.then(|| Program::load(name, "p.w".into(), src))).flatten()
    });
    let programs: Vec<Program> = programs.into_iter().flatten().collect();
    let (compiled, refused, wrong) = sorted(&programs);
    println!(
        "selfhost generated: {compiled} compiled of {} accepted",
        programs.len()
    );
    write_refusals(refused);
    no_drift(&wrong);
    assert!(
        compiled * 8 >= programs.len(),
        "only {compiled} of {} accepted programs are in the slice",
        programs.len()
    );
}

/// The two programs the design was proved on, at the shape each part of the pipeline first met:
/// a value, then a struct in memory, a branch, and one function at two types.
#[test]
fn compiles_the_first_programs() {
    let pick = "struct P: forget copy { x: Int, y: Int }\n\
        fn pick<T: copy>(c: Bool, a: T, b: T) -> T { if c { a } else { b } }\n\
        fn main() -> Int {\n\
            let p = P { x: 3, y: 4 };\n\
            let q = pick<P>(p.x < p.y, p, P { x: 0, y: 0 });\n\
            if q.y == 4 { q.x +% pick<Int>(false, 1, 39) } else { 0 }\n\
        }\n";
    let programs = [("sum", "fn main() -> Int { 40 +% 2 }\n"), ("pick", pick)];
    let load = |(name, src): (&str, &str)| Program::load(name.into(), "p.w".into(), src.into());
    all_same(&programs.map(|p| load(p).expect("it has a `main`")));
}

/// The programs of tests/selfhost_native/, each written for one thing lowering must get right, are
/// in the slice: none is refused.
#[test]
fn compiles_the_named_programs() {
    let files = common::case_files(root(), "tests/selfhost_native");
    assert!(!files.is_empty(), "no program");
    let programs: Vec<Program> = (files.iter())
        .map(|f| Program::file(f).expect("it has a `main`"))
        .collect();
    all_same(&programs);
}

/// Links `ir` into `exe` as `weir build -O` links a program.
fn link(ir: &str, exe: &Path) {
    let opts = BuildOpts {
        opt: OptLevel::O2,
        ..BuildOpts::O0
    };
    compile_llvm(ir, exe, opts).unwrap_or_else(|e| panic!("clang refuses the IR: {e:?}"));
}

/// The backend's IR of `selfhost/<main>.weir`, whose Core W is written in `dir`.
fn selfhost_ir(exe: &Path, dir: &Scratch, main: &str) -> String {
    let p = Program::file(&root().join(format!("selfhost/{main}.weir"))).expect("it elaborates");
    std::fs::write(dir.join("whole.w"), p.core).expect("write its Core W");
    match emitted(exe, main, dir.path(), "whole.w") {
        Ok(ir) => ir,
        Err(Verdict::Refused(w) | Verdict::Wrong(w)) => panic!("{main}: {w}"),
        Err(Verdict::Same | Verdict::Rejected | Verdict::Endless) => {
            unreachable!("a verdict without a run")
        }
    }
}

/// `selfhost/<main>.weir` built by the backend prints on every corpus file what `weir build -O`'s
/// binary prints, and exits as it does.
fn agrees_on_the_corpus(main: &str) {
    let dir = Scratch::new("selfhost-native-stage");
    let (mine, theirs) = (dir.join("mine"), dir.join("theirs"));
    link(&selfhost_ir(&backend().exe, &dir, main), &mine);
    let src = format!("selfhost/{main}.weir");
    let built = weir(&["build", "-O", &src, "-o", utf8(&theirs)]);
    assert!(built.status.success(), "{main}: {built:?}");
    let mut files = common::case_files(root(), "tests/corpus/accept");
    files.extend(common::case_files(root(), "tests/corpus/reject"));
    assert!(files.len() > 6000, "only {} corpus files", files.len());
    let bad = par_map(&files, |f| {
        let file = f.strip_prefix(root()).expect("a corpus file");
        let run = |exe: &Path| {
            let out = Command::new(exe).current_dir(root()).arg(file).output();
            let out = out.expect("run a stage");
            (out.status.code(), out.stdout, out.stderr)
        };
        (run(&mine) != run(&theirs)).then(|| format!("{}: {main} differs", utf8(file)))
    });
    let bad: Vec<String> = bad.into_iter().flatten().collect();
    no_drift(&bad);
}

#[test]
fn stage_lexer_agrees_on_every_corpus_file() {
    agrees_on_the_corpus("lex");
}

#[test]
fn stage_round_trip_agrees_on_every_corpus_file() {
    agrees_on_the_corpus("roundtrip");
}

/// The backend compiled by itself is the backend: the first is `weir build`'s, the second what the
/// first makes of the backend's own Core W, the third what the second makes; the second's and the
/// third's IR are one text.
#[test]
fn stage_backend_compiles_itself() {
    let dir = Scratch::new("selfhost-native-stage");
    let second_ir = selfhost_ir(&backend().exe, &dir, "compile");
    let second = dir.join("second");
    link(&second_ir, &second);
    let third_ir = selfhost_ir(&second, &dir, "compile");
    if second_ir != third_ir {
        let line = (second_ir.lines().zip(third_ir.lines())).position(|(a, b)| a != b);
        panic!("the third stage's IR differs from the second's, first at line {line:?}");
    }
}

/// `native::check` finds what it is for.
#[test]
fn the_mid_level_checker_finds_faults() {
    let out = weir(&["test", "selfhost/native/check.weir"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
}

/// `selfhost/native/op.weir` names every built-in once, as lowered or as refused: a call of one it
/// lacked would be taken for a call of a local of that name.
#[test]
fn every_built_in_is_lowered_or_refused() {
    let table = std::fs::read_to_string(root().join("selfhost/native/op.weir"))
        .expect("read the built-ins' table");
    let mut got: Vec<&str> = (table.lines())
        .filter_map(|l| {
            let l = l.trim_start();
            let name = l.strip_prefix("Named { name: \"").or(l.strip_prefix('"'))?;
            name.split_once('"').map(|(name, _)| name)
        })
        .collect();
    let mut want: Vec<&str> = weir::syntax::Builtin::all().map(|b| b.name()).collect();
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want);
}

/// `selfhost/native/prelude.weir` holds the prelude's Core W without its comments.
#[test]
fn the_prelude_is_weirs() {
    let lines = std::fs::read_to_string(root().join("selfhost/native/prelude.weir"))
        .expect("read the prelude module");
    let got: Vec<String> = (lines.lines())
        .filter_map(|l| l.strip_prefix("    \"")?.strip_suffix("\","))
        .map(|l| l.replace("\\\"", "\"").replace("\\\\", "\\"))
        .collect();
    let want: Vec<&str> = (weir::prelude::PRELUDE.lines())
        .filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with("//"))
        .collect();
    assert_eq!(got, want);
}
