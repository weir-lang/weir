//! The native backend written in Weir (`selfhost/compile.weir`, docs/research/selfhost-native.md)
//! against `weir run` and `weir build`: over every accept case and every example it either refuses
//! the program or compiles it to one that prints the same, ends the same and exits the same. Where the
//! two part, `weir run` is right.
//!
//! A refusal is counted, never a failure, so the count of programs compiled is pinned: it may only
//! rise, and raising it is part of the change that adds what they use. Every program compiled has
//! passed the backend's own check of its mid-level code.
//!
//! The `stage_` tests compile the self-hosted programs themselves: the lexer, the round trip and
//! the backend. As tests/selfhost.rs, in no landing that leaves selfhost/ as it is: `just background` runs it.

mod common;
#[allow(dead_code)] // generate.rs lints the generator
mod generator;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use common::{OutputWithin, Scratch, par_map};
use generator::io::generate_io;
use generator::{SplitMix, generate};
use weir::Analysis;
use weir::interp::{self, ExploreBudget, Limits, Rare, Steer, StopOn};
use weir::native::{self, BuildOpts, EmitOpts, OptLevel, compile_llvm};

/// How many of `surface_programs` the whole compiler, `selfhost/weirc.weir`, compiles.
const COMPILED_WHOLE: usize = 2152;

/// The programs whose arena, in a struct a `with`'s state holds over a user allocator, the backend
/// releases as R-Owner clause 10 says and `weir run` and `weir build` do not: a block fewer is left.
const HELD: [&str; 2] = [
    "tests/corpus/accept/A-bound-carrier-state-shared-owned-struct-quiet.w",
    "tests/corpus/accept/A-migrate-state-owner-forget-struct.w",
];

/// The programs that take fewer blocks from the root's heap than `weir build`'s: a frame on a cycle
/// of suspending calls comes from there, and which calls are on one is the compiler's (decision
/// 16073).
const FEWER: [&str; 1] = ["tests/corpus/accept/A-cancel-cleanup-read-before.w"];

/// Those that take more, for the same reason: here the frame of a clause that runs above itself,
/// which `weir build` takes from the heap only on a branch the run does not reach.
const MORE: [&str; 1] = ["tests/corpus/accept/A-shield-around-resume-clause.w"];

/// The tracked programs `weir run` takes another way than the two compilers past the default coins:
/// it numbers its scheduler's choices among a program's, and answers a linked handler as its model
/// may (W-Root clause 6).
const OTHER_WAY: [&str; 10] = [
    "examples/deadlines.weir",
    "examples/ffi/sqlite/sqlite.weir",
    "tests/corpus/accept/A-exec-held-hop-moves-continuation.w",
    "tests/corpus/accept/A-exec-held-inline-stays.w",
    "tests/corpus/accept/A-exit-serve-nursery.w",
    "tests/corpus/accept/A-foreign-effect.w",
    "tests/surface/accept/A-exit-serve-nursery.weir",
    "tests/surface/accept/A-foreign-effect.weir",
    "tests/surface/accept/A-foreign-mock.weir",
    "tests/std/net_cancel_in_sleep.weir",
];

/// The programs whose value or trace on threads is the schedule's.
const SCHEDULED: [&str; 7] = [
    "examples/http/blocking_selftest.weir",
    "examples/kvd.weir",
    "tests/corpus/accept/A-io-timer-waits-for-sleeper.w",
    "tests/corpus/accept/A-par-backing-clause-above-ends-first.w",
    "tests/corpus/accept/A-par-handover-last-runnable.w",
    "tests/corpus/accept/A-slots-store-take-before-new.w",
    "tests/std/signal_raced.weir",
];

/// The programs whose trace on threads is the schedule's and whose value is not: tests/native.rs's
/// `par_threaded_membership` holds the corpus ones' order to the model. A client of the HTTP
/// self-test is a task of its own, which prints its label once it is answered.
const TRACED: [&str; 7] = [
    "examples/http/evented_selftest.weir",
    "tests/corpus/accept/A-exit-serve-nursery.w",
    "tests/corpus/accept/A-framealloc-slots-backing.w",
    "tests/corpus/accept/A-io-timers-before-sleeper-tie.w",
    "tests/corpus/accept/A-portable-callback-spawn.w",
    "tests/corpus/accept/A-sharecap-stateless-slots-backing.w",
    "tests/surface/accept/A-exit-serve-nursery.weir",
];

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

/// `selfhost/compile.weir`.
fn backend() -> PathBuf {
    selfhost::ASM.program("compile")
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
/// where its coins say so, tracing at every turn. A thread's stack is 8 MB and its malloc arena 64:
/// the 256 threads of playground/landing/runtimes.weir map 4,029 MB, one arena short of 4 GB.
const RUN_LIMIT: Duration = Duration::from_secs(5);
const RUN_MEMORY: &str = "8388608";

/// What a run printed, the site of a halt cut.
fn without_sites(out: &[u8]) -> String {
    let text = String::from_utf8_lossy(out);
    let lines = text.lines().map(|l| match l.rsplit_once("\" at ") {
        Some((said, _)) if l.starts_with("outcome: halt ") => format!("{said}\""),
        _ => l.to_string(),
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The machine steps `weir run` may take for one program: most take under a thousandth.
const RUN_FUEL: &str = "3000000";

/// The end of a run in which nothing can go on.
const DEADLOCK: &str = "outcome: inconclusive (deadlock)";

/// What `weir run` prints for `p`, its `coin()`s answering as `coins` says; `None` when a limit
/// ended it first.
fn interpreted(dir: &Path, p: &Program, coins: &str) -> Option<String> {
    // A generated program has no file yet.
    let file = match root().join(&p.path) {
        f if f.exists() => f,
        _ => {
            let f = dir.join("run.w");
            std::fs::write(&f, &p.src).expect("write the program");
            f
        }
    };
    let mut args = vec!["run", "--max-fuel", RUN_FUEL];
    if !coins.is_empty() {
        args.extend(["--coins", coins]);
    }
    args.push(utf8(&file));
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir)
        .env("WEIR_DEVICE", "sim")
        .args(args)
        .output()
        .expect("run weir");
    let said = without_sites(&out.stdout);
    let ended = |l: &str| {
        l.starts_with("outcome: ") && (l == DEADLOCK || !l.starts_with("outcome: inconclusive"))
    };
    said.lines().any(ended).then_some(said)
}

/// How the branches of a `par` run.
#[derive(Clone, Copy)]
enum Branches {
    /// In turns, as `weir run`'s do.
    Turns,
    Threads,
}

/// Runs program `which` of the batch `exe`, its `coin()`s answering as `coins` says
/// (`WEIR_RT=--coins`), on the simulated device, so that it finds nothing an earlier run left;
/// `None` when a limit ended it.
fn ran(exe: &Path, which: &str, coins: &str, par: Branches) -> Option<Ran> {
    // The host may be out of threads for a moment, which the report says.
    let starts =
        |r: &Option<Ran>| !(r.as_ref()).is_some_and(|r| r.said.contains("\nthreads refused: "));
    for _ in 0..5 {
        let r = ran_once(exe, which, coins, par);
        if starts(&r) {
            return r;
        }
        std::thread::sleep(Duration::from_secs(1));
    }
    ran_once(exe, which, coins, par)
}

fn ran_once(exe: &Path, which: &str, coins: &str, par: Branches) -> Option<Ran> {
    let counts = exe.with_extension("heap");
    let _ = std::fs::remove_file(&counts);
    let coins = match coins {
        "" => String::new(),
        c => format!("--coins {c} "),
    };
    let turns = match par {
        Branches::Turns => "--sequential-par ",
        Branches::Threads => "",
    };
    let rt = format!(
        "{turns}--report {coins}--alloc-count-file {}",
        utf8(&counts)
    );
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
    Some(Ran {
        said: without_sites(&out.stdout),
        code: out.status.code(),
        heap: std::fs::read_to_string(&counts).unwrap_or_default(),
    })
}

impl Ran {
    /// How many blocks it took from the root's heap, and how many it never freed.
    fn blocks(&self) -> Option<(u64, u64)> {
        let (taken, left) = self.heap.trim().split_once(' ')?;
        Some((taken.parse().ok()?, left.parse().ok()?))
    }

    /// Whether this run of the program `name` did what `weir build`'s, `want`, did: one of `FEWER`
    /// may take fewer blocks, one of `MORE` more, one of `HELD` leave fewer.
    fn as_built(&self, want: &Ran, name: &str) -> bool {
        let blocks = self.blocks().zip(want.blocks());
        let same = blocks.is_some_and(|((taken, left), (took, kept))| {
            (taken == took
                || FEWER.contains(&name) && taken < took
                || MORE.contains(&name) && taken > took)
                && (left == kept || HELD.contains(&name) && left < kept)
        });
        self.said == want.said && self.code == want.code && same
    }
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

/// Programs `weir check` accepts that weirc's `--check` refuses.
const CORE_REFUSED: [&str; 13] = [
    // As docs/core.md does (R-Loan clauses 21 and 28), and `weir check` is to: an element of a
    // call's result that lends nothing (spikes/r15753-round/findings.md 45).
    "tests/rust-oracle/borrowck/issue-17263.weir",
    "tests/rust-oracle/borrowck/issue-81365-6.weir",
    // The rest the two checkers say apart, and which is right is open. A cursor re-pointed in a
    // loop keeps, by weirc, the loan of the place it left:
    "tests/rust-oracle/nll/polonius--iterating-updating-mutref--3.weir",
    // By weirc a borrow a call returns keeps the exclusive loan of what it was made from:
    "tests/rust-oracle/borrowck/call-and-ref-option-mutate.weir",
    "tests/rust-oracle/borrowck/two-phase-across-loop.weir",
    // An invariant whose bound is a `const` expression gives weirc no fact at the index:
    "tests/surface/accept/A-fact-const-expr-invariant.weir",
    // An array local a loop fills by a copied field's elements (selfhost/opt/recur.weir `Sum::add`)
    // has no length to weirc, which says R-EntryFact; the self-hosted `weir check` takes it.
    "selfhost/mutants.weir",
    // R-Loan clause 30 (decision 17176) is `weir check`'s alone yet: two places of one value are
    // apart to it where their steps are.
    "tests/corpus/accept/A-loan-two-muts-of-one-value.w",
    "tests/surface/accept/A-closure-performs-param-row.weir",
    "tests/surface/accept/A-loan-elements-of-two-halves.weir",
    "tests/surface/accept/A-loan-exchange-of-a-pointer-beside-another.weir",
    "tests/surface/accept/A-loan-half-written-by-what-holds-it.weir",
    "tests/surface/accept/A-loan-two-muts-of-one-value-surface.weir",
];

/// The IR the backend `exe` makes of the Core W file `file` of directory `dir`, its mid-level code
/// checked, and by weirc its Core W; or its verdict, of the program `name`.
fn emitted(exe: &Path, name: &str, dir: &Path, file: &str) -> Result<String, Verdict> {
    // One that never ends takes memory until the host has none.
    let ended = Command::new(exe)
        .current_dir(dir)
        .args((!CORE_REFUSED.contains(&name)).then_some("--check"))
        .arg(file)
        .output_within(Duration::from_secs(300));
    let out = match ended {
        Ok(out) => out,
        Err(e) => return Err(Verdict::Wrong(format!("{name}: the backend: {e}"))),
    };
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
/// The IR of a batch, in bytes: a binary past 2 GiB cannot name its own places.
const BATCH_IR: usize = 200 << 20;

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

/// `ir` as the object `<sym>.o` of `dir`, its `main` renamed `sym` and what else it exports its
/// own: another of the batch may export the same.
fn object(dir: &Path, sym: &str, ir: &str) -> Result<(), String> {
    // At a line's start: the compiler's own IR holds the text in a string too.
    let main = "\ndefine i32 @main(";
    assert_eq!(ir.matches(main).count(), 1, "one C `main`");
    let file = format!("{sym}.ll");
    let mut text = String::with_capacity(ir.len() + 64);
    for line in ir.split_inclusive('\n') {
        if let Some(rest) = line.strip_prefix("define i32 @main(") {
            _ = write!(text, "define i32 @{sym}({rest}");
        } else if let Some(rest) = line.strip_prefix("define ")
            && !rest.starts_with("internal ")
        {
            text.push_str("define internal ");
            text.push_str(rest);
        } else if line.starts_with('@')
            && let Some((name, rest)) = line.split_once(" = global ")
            && !name.contains(' ')
        {
            _ = write!(text, "{name} = internal global {rest}");
        } else {
            text.push_str(line);
        }
    }
    std::fs::write(dir.join(&file), text).expect("write the IR");
    clang(dir, &["-O0", "-Wno-override-module", "-c", &file])
}

/// The path of a program that has no file.
const GENERATED: &str = "p.w";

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
            let opts = weir::cli::Command::Elaborate { reached: false }.load_options(false);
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
/// `weir build`'s, or with `weir run` alone where `weir build` refuses the program; `rt` holds the
/// runtime's objects.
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
            Some(Err(_)) => Ok(false),
            Some(Ok(want)) => object(dir.path(), &format!("t{k}"), &want)
                .map(|()| true)
                .map_err(|e| format!("clang refuses `weir build`'s IR: {e}")),
        };
        let got = object(dir.path(), &format!("m{k}"), ir);
        let got = got.map_err(|e| format!("clang refuses the IR: {e}"));
        match want.and_then(|built| got.map(|()| built)) {
            Ok(built) => {
                objects.push((k, built));
                verdicts.push(None);
            }
            Err(e) => verdicts.push(Some(Verdict::Wrong(format!("{}: {e}", p.name)))),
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
    for sym in objects.iter().flat_map(|(k, built)| {
        let theirs = built.then(|| format!("t{k}"));
        [format!("m{k}")].into_iter().chain(theirs)
    }) {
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
    // What `--link-lib` gives `weir build` for the one example over a library.
    if (programs.iter()).any(|(p, _)| p.core.contains("link \"sqlite3_")) {
        args.push("-lsqlite3".into());
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    clang(dir.path(), &args).unwrap_or_else(|e| {
        let of: Vec<&str> = programs.iter().map(|(p, _)| p.name.as_str()).collect();
        panic!("link a batch of {of:?}: {e}")
    });
    let exe = dir.join("all");
    for (k, built) in objects {
        let p = programs[k].0;
        verdicts[k] = Some(match built {
            true => agree(&exe, k, p),
            false => agree_alone(&exe, k, p),
        });
    }
    (verdicts.into_iter())
        .map(|v| v.expect("every program is judged"))
        .collect()
}

/// Whether program `k` of the batch `exe`, which `weir build` refuses, does what `weir run` says,
/// exits as that outcome does and leaves no block.
fn agree_alone(exe: &Path, k: usize, p: &Program) -> Verdict {
    let said = interpreted(exe.parent().expect("a directory"), p, "");
    let got = ran(exe, &format!("m{k}"), "", Branches::Turns);
    match (&got, said) {
        (Some(g), Some(said))
            if g.said == said
                && g.code == native::report_status(&said)
                && g.blocks().is_some_and(|(_, left)| left == 0) =>
        {
            Verdict::Same
        }
        (_, said) => Verdict::Wrong(format!("{}: got {got:?}, `weir run` {said:?}", p.name)),
    }
}

/// The answers the programs with a choice run under: the indices of the `true` ones.
const COINS: [&str; 5] = ["", "0", "1", "0,1", "0,1,2,3,4,5,6,7"];

/// Whether `said` ends as one of the outcomes that the header of case `src` lists for its schedules.
fn one_of(src: &str, said: &str) -> bool {
    let listed = src.lines().find_map(|l| l.strip_prefix("//~ OUTCOMES "));
    let ended = said.lines().find_map(|l| l.strip_prefix("outcome: "));
    listed.is_some_and(|l| l.split(" | ").any(|o| Some(o.trim()) == ended))
}

/// Whether `p` is a generated program whose executor drains its table in two branches, which decide
/// between them who completes an op, who finds none and what is cancelled: how it ends is the
/// schedule's.
fn drains_by_two(p: &Program) -> bool {
    p.path == GENERATED && p.core.contains("par[th] i in 0..2 {")
}

/// The line of a report that says how the run ended.
fn outcome(said: &str) -> Option<&str> {
    said.lines().find(|l| l.starts_with("outcome: "))
}

/// The paths of each of `reaches`'s explorations, and how many seeds its deeper search takes.
const REACH_PATHS: usize = 20_000;
const REACH_SEEDS: u64 = 8;

/// Whether `weir explore` of the generated program `src` reaches the outcome `want`: by its default
/// bounds, or by more preemptions along sampled paths, which an outcome that takes several needs. The
/// paths are counted, never the time, so that no verdict is the host's load. What the simulated
/// device never does natively, a short count or a completion out of order, reaches nothing.
fn reaches(src: &str, want: &str) -> bool {
    let an = Analysis::load(GENERATED, src, &weir::package::FsLoader, Default::default());
    let idx = an.accepted().expect("an accepted program");
    let limits = [Rare::Reorder, Rare::Short, Rare::WouldBlock]
        .into_iter()
        .fold(Limits::default(), |l, r| l.with(r, 0));
    let deeper = (1..=REACH_SEEDS).map(|seed| {
        let steer = Steer::Grow {
            seed,
            deviations: 8,
        };
        (limits.with(Rare::Preempt, 8), steer)
    });
    std::iter::once((limits, Steer::Enumerate))
        .chain(deeper)
        .any(|(limits, steer)| {
            let budget = ExploreBudget {
                paths: REACH_PATHS,
                jobs: common::jobs(),
                checkpoint_bytes: 64 << 20,
                steer,
                ..ExploreBudget::default()
            };
            let (_, paths, _) =
                interp::explore_recorded(&idx, "main", limits, budget, StopOn::Violation);
            (paths.iter().filter_map(|p| p.run.as_ref())).any(|r| {
                let said = an.sources().show(r).to_string();
                outcome(&without_sites(said.as_bytes())) == Some(want)
            })
        })
}

/// Whether the run `got` of `p` on threads is right, the run in turns being `want`.
fn right_on_threads(p: &Program, got: &Ran, want: &Ran) -> bool {
    // How many blocks it takes there may be the schedule's, `weir build`'s too.
    let left = |r: &Ran| r.blocks().map(|(_, left)| left);
    let reported = got.code == native::report_status(&got.said);
    if drains_by_two(p) {
        let ended = outcome(&got.said);
        // A halt and a deadlock free nothing.
        let frees =
            ended.is_some_and(|o| !o.starts_with("outcome: value ")) || left(got) == left(want);
        return reported
            && frees
            && (ended == outcome(&want.said) || ended.is_some_and(|o| reaches(&p.src, o)));
    }
    let listed = one_of(&p.src, &got.said) && reported;
    let name = p.name.as_str();
    let said = got.said == want.said
        || SCHEDULED.contains(&name)
        || TRACED.contains(&name) && outcome(&got.said) == outcome(&want.said);
    (listed || said && got.code == want.code) && left(got) == left(want)
}

/// Whether both sides of program `k` of the batch `exe` do the same, whatever its coins, and by the
/// default ones on threads too.
fn agree(exe: &Path, k: usize, p: &Program) -> Verdict {
    // The prelude's executors flip one at each suspension.
    let executes = ["LocalExecutor", "WorkStealing"]
        .iter()
        .any(|e| p.core.contains(e));
    let chooses = executes || p.core.contains("coin()") || p.core.contains("choice(");
    let name = p.name.as_str();
    let mut ended = false;
    let coins = &COINS[..if chooses { COINS.len() } else { 1 }];
    let dir = exe.parent().expect("a directory");
    // A program of selfhost/ is three minutes' loading for each of its runs, so they go at once: one
    // after another, a sample that drew selfhost/fuzz.weir held a landing for 40 minutes.
    let apart = p.name.starts_with("selfhost/");
    let mut said: Vec<Option<String>> = Vec::new();
    if apart {
        said = std::thread::scope(|s| {
            let runs: Vec<_> = (coins.iter())
                .map(|coins| s.spawn(|| interpreted(dir, p, coins)))
                .collect();
            (runs.into_iter())
                .map(|r| r.join().expect("run weir"))
                .collect()
        });
    }
    for (i, coins) in coins.iter().enumerate() {
        let Some(want) = ran(exe, &format!("t{k}"), coins, Branches::Turns) else {
            continue;
        };
        // Out of stack, which ends a run before it reports: `weir run` counts no frame's bytes.
        if want.code == Some(9) && want.said.is_empty() {
            continue;
        }
        ended = true;
        let at = format!("{} (coins {coins:?})", p.name);
        // Two runs that never started would agree.
        if !want.said.contains("outcome: ") || want.heap.is_empty() {
            return Verdict::Wrong(format!("{at}: `weir build`'s binary did not run: {want:?}"));
        }
        let got = ran(exe, &format!("m{k}"), coins, Branches::Turns);
        let same = got.as_ref().is_some_and(|g| g.as_built(&want, name));
        if !coins.is_empty() && (OTHER_WAY.contains(&name) || p.path == GENERATED) && same {
            continue;
        }
        // `weir run` has the say: a fault both compilers share is one of the backend's too, and one
        // of `weir build` alone is not the backend's.
        let said = if apart {
            said[i].take()
        } else {
            interpreted(dir, p, coins)
        };
        if let Some(said) = said {
            if got.as_ref().is_none_or(|g| g.said != said) {
                return Verdict::Wrong(format!("{at}: got {got:?}, `weir run` {said:?}"));
            }
            if want.said != said {
                eprintln!("{at}: `weir build` {:?}, `weir run` {said:?}", want.said);
                continue;
            }
        }
        if !same {
            return Verdict::Wrong(format!("{at}: got {got:?}, `weir build` {want:?}"));
        }
        if !coins.is_empty() || !p.core.contains("par[") {
            continue;
        }
        let got = ran(exe, &format!("m{k}"), coins, Branches::Threads);
        let same = got.as_ref().is_some_and(|g| right_on_threads(p, g, &want));
        if !same {
            return Verdict::Wrong(format!("{at}, on threads: got {got:?}, in turns {want:?}"));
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
    judge_ir(programs, |p| {
        let dir = Scratch::new("selfhost-native");
        std::fs::write(dir.join("p.w"), &p.core).expect("write the program");
        emitted(&exe, &p.name, dir.path(), "p.w")
    })
}

/// What becomes of each of `programs` by the IR `emit` makes of it, held against what `weir build`
/// does.
fn judge_ir(
    programs: &[Program],
    emit: impl Fn(&Program) -> Result<String, Verdict> + Sync,
) -> Vec<Verdict> {
    let mut verdicts = par_map(programs, emit);
    let compiled: Vec<usize> = (0..programs.len())
        .filter(|&i| verdicts[i].is_ok())
        .collect();
    let rt = Scratch::new("selfhost-native-rt");
    runtime(rt.path());
    let mut batches: Vec<Vec<usize>> = Vec::new();
    let mut held = 0;
    for &i in &compiled {
        let size = verdicts[i].as_ref().map_or(0, String::len);
        match batches.last_mut() {
            Some(b) if b.len() < BATCH && held + size <= BATCH_IR => b.push(i),
            _ => {
                held = 0;
                batches.push(vec![i]);
            }
        }
        held += size;
    }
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

/// The programs of selfhost/ whose IR takes clang minutes each, or that both compilers' builds of
/// make a binary past 2 GiB (`cases` and `gate`, as large as `weir`): `stage_compiler_compiles_itself` and
/// tests/selfhost_x86.rs compile what they are made of, and the other suites run them.
const WHOLE_TOOLS: [&str; 12] = [
    "selfhost/asm.weir",
    "selfhost/cases.weir",
    "selfhost/check.weir",
    "selfhost/gate.weir",
    "selfhost/lsp.weir",
    "selfhost/play.weir",
    "selfhost/run.weir",
    "selfhost/tests.weir",
    "selfhost/vet.weir",
    "selfhost/wasm.weir",
    "selfhost/weir.weir",
    "selfhost/weirc.weir",
];

/// Every tracked `.weir` program of the suites' cases and the examples but those of `WHOLE_TOOLS`.
fn surface_programs() -> Vec<PathBuf> {
    let mut files = common::surface_example_files();
    for dir in [
        "selfhost",
        "tests/cli",
        "tests/native",
        "tests/rust-oracle/borrowck",
        "tests/rust-oracle/closures",
        "tests/rust-oracle/miri-both",
        "tests/rust-oracle/miri-sb",
        "tests/rust-oracle/miri-tb",
        "tests/rust-oracle/moves",
        "tests/rust-oracle/nll",
        "tests/rust-oracle/span",
        "tests/selfhost_elab",
        "tests/std",
        "tests/surface/accept",
    ] {
        let of = common::case_files_ext(root(), dir, "weir");
        assert!(!of.is_empty(), "no program in {dir}");
        files.extend(of);
    }
    files.retain(|f| {
        let f = f.strip_prefix(root()).expect("in the repository");
        !WHOLE_TOOLS.iter().any(|t| f == Path::new(t))
    });
    files
}

/// How many of `programs` are compiled as `weir build` does by their `verdicts`, the ones refused,
/// each after what was said, and what is wrong with the others.
fn sorted(programs: &[Program], verdicts: Vec<Verdict>) -> (usize, Vec<String>, Vec<String>) {
    let (mut compiled, mut refused, mut wrong) = (0, Vec::new(), Vec::new());
    for (v, p) in verdicts.into_iter().zip(programs) {
        match v {
            Verdict::Same => compiled += 1,
            Verdict::Refused(why) => refused.push(format!("{}\t{}", why.trim_end(), p.name)),
            Verdict::Wrong(w) => wrong.push(w),
            Verdict::Rejected => {}
            // One that ends just in time moves the count with the host's load.
            Verdict::Endless => eprintln!("{}: ended under no coins in {RUN_LIMIT:?}", p.name),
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

/// A program no sample holds: its handlers make an instance of half the checker each. weirc makes
/// 613 MB of IR of it, and `weir build`'s lowering, done in this process, passes 13 GB: GitHub's
/// runner of 16 GB ended wherever a sample's turn drew it.
const WIDE: &str = "selfhost/fuzz.weir";

/// The part of `files` this run judges (`selfhost::sample`), and whether it is the whole: the counts
/// are judged only then.
fn sampled(files: Vec<PathBuf>) -> (Vec<PathBuf>, bool) {
    let (first, step) = selfhost::sample();
    let whole = step == 1;
    let turn = files.into_iter().skip(first).step_by(step);
    (
        turn.filter(|f| whole || !f.ends_with(WIDE)).collect(),
        whole,
    )
}

#[test]
fn compiles_as_weir_build() {
    let (files, _) = sampled(programs());
    let programs = par_map(&files, |f| Program::file(f));
    let programs: Vec<Program> = programs.into_iter().flatten().collect();
    let (_, refused, wrong) = sorted(&programs, judge(&programs));
    no_drift(&wrong);
    assert!(refused.is_empty(), "refused: {refused:#?}");
}

/// The whole compiler, from `.weir` text to IR: every tracked program `weir check` accepts either
/// compiles to one that runs as `weir run`'s, or is refused with a name for what is missing. A
/// halt, or IR that clang refuses, is wrong.
#[test]
fn the_compiler_compiles_or_refuses_every_program() {
    let exe = selfhost::ASM.program("weirc");
    let (files, whole) = sampled(surface_programs());
    let programs = par_map(&files, |f| Program::file(f));
    let programs: Vec<Program> = programs.into_iter().flatten().collect();
    // What its checker alone refuses, which tests/selfhost_check.rs holds to this list.
    let known = root().join("tests/selfhost_check/known");
    let known = std::fs::read_to_string(known).expect("the verdicts given apart");
    let apart = |name: &str| {
        (known.lines()).any(|l| {
            l.strip_prefix("accepted ")
                .and_then(|l| l.split(' ').next())
                == Some(name)
        })
    };
    let verdicts = judge_ir(&programs, |p| {
        // It is run at the root, where `std/` is.
        match emitted(&exe, &p.name, root(), &p.name) {
            Err(Verdict::Refused(why)) if !why.contains("outside the slice: ") => {
                let an = Analysis::load(
                    &p.path,
                    &p.src,
                    &weir::package::FsLoader,
                    Default::default(),
                );
                Err(match an.accepted() {
                    Some(_) if apart(&p.name) => Verdict::Rejected,
                    Some(_) => Verdict::Wrong(format!("{}: refused without a name: {why}", p.name)),
                    // What its `--check` says of a program `weir check` rejects too.
                    None => Verdict::Rejected,
                })
            }
            v => v,
        }
    });
    let (compiled, refused, wrong) = sorted(&programs, verdicts);
    let of = compiled + refused.len();
    write_refusals(refused);
    no_drift(&wrong);
    assert!(
        !whole || compiled == COMPILED_WHOLE,
        "{compiled} programs compiled, of {of}: raise `COMPILED_WHOLE` when it rose, never lower it"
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
        let accepted = Analysis::load(
            GENERATED,
            &src,
            &weir::package::FsLoader,
            Default::default(),
        )
        .accepted()
        .is_some();
        let name = format!("{kind} {seed}");
        (accepted.then(|| Program::load(name, GENERATED.into(), src))).flatten()
    });
    let programs: Vec<Program> = programs.into_iter().flatten().collect();
    let (compiled, refused, wrong) = sorted(&programs, judge(&programs));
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

/// A program two branches drain may end on threads as the model lets it: by who finds nothing to
/// complete, by what is cancelled, by a deadlock. What the model never does, or a block it leaves,
/// is wrong as ever.
#[test]
fn drains_by_two_end_as_the_model_lets_them() {
    let count = include_str!("selfhost_native/drains/count.w");
    let cancel = include_str!("selfhost_native/drains/cancel.w");
    let deadlock = cancel.replace("    once accept(", "    linear accept(");
    let programs = [
        (count, "value 0", "value 1"),
        (cancel, "value 1", "value 0"),
        (&deadlock, "value 1", "inconclusive (deadlock)"),
    ]
    .map(|(src, turns, threads)| {
        let p = Program::load(threads.into(), GENERATED.into(), src.into()).expect("a `main`");
        let ran = |ended: &str, left: u64| {
            let said = format!("outcome: {ended}\ntrace: ");
            Ran {
                code: native::report_status(&said),
                said,
                heap: format!("9 {left}"),
            }
        };
        let want = ran(turns, 0);
        assert!(right_on_threads(&p, &ran(threads, 0), &want), "{threads}");
        assert!(!right_on_threads(&p, &ran(turns, 1), &want), "{threads}");
        p
    });
    // The whole search, so of one program.
    assert!(!reaches(count, "outcome: value 7"));
    all_same(&programs);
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
    let load = |(name, src): (&str, &str)| Program::load(name.into(), GENERATED.into(), src.into());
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

/// A slot aligned to a page is one after the optimiser too: clang 23 moves the prologue that would
/// align an `alloca` to 4,096 bytes into a `switch` arm, past which the jump table goes.
#[test]
fn page_aligned_slots_survive_the_optimiser() {
    let files = common::case_files(root(), "tests/selfhost_native");
    let programs: Vec<Program> = (files.iter())
        .map(|f| Program::file(f).expect("it has a `main`"))
        .filter(|p| p.core.contains("align(4096)"))
        .collect();
    assert!(programs.len() >= 3, "only {} programs", programs.len());
    let bad = par_map(&programs, |p| {
        let dir = Scratch::new("selfhost-native-page");
        let exe = dir.join("page");
        link(&ir_of(&backend(), &dir, &p.name, &p.core), &exe);
        let said = interpreted(dir.path(), p, "").expect("it ends");
        let got = ran(&exe, "", "", Branches::Turns);
        let same = got.as_ref().is_some_and(|g| g.said == said);
        (!same).then(|| format!("{}: got {got:?}, `weir run` {said:?}", p.name))
    });
    no_drift(&bad.into_iter().flatten().collect::<Vec<_>>());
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
    ir_of(exe, dir, main, &p.core)
}

/// The backend's IR of program `main`, whose Core W is `core`, written in `dir`.
fn ir_of(exe: &Path, dir: &Scratch, main: &str, core: &str) -> String {
    std::fs::write(dir.join("whole.w"), core).expect("write its Core W");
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
    let ir = selfhost_ir(&backend(), &dir, main);
    runs_as_weir_build(&dir, main, &ir);
}

/// The program `ir` is linked into prints on every corpus file what `weir build -O`'s binary of
/// `selfhost/<main>.weir` prints, and exits as it does.
fn runs_as_weir_build(dir: &Scratch, main: &str, ir: &str) {
    let (mine, theirs) = (dir.join("mine"), dir.join("theirs"));
    link(ir, &mine);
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

/// What the compiler `exe` makes of `selfhost/<main>.weir`, its mid-level code checked.
fn compiled(exe: &Path, main: &str) -> String {
    let out = Command::new(exe)
        .current_dir(root())
        .args(["--check", &format!("selfhost/{main}.weir")])
        .output()
        .expect("run the compiler");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{main}: {}: {said}", out.status);
    String::from_utf8(out.stdout).expect("the IR is UTF-8")
}

/// From `.weir` text to a binary by a program written in Weir and clang alone. The first
/// `selfhost/weirc.weir` makes the second from its own source, and the second the third: the
/// second's and the third's IR are one text. What the second makes of the lexer and the round trip
/// runs as `weir build`'s, and what it makes of the backend compiles as `backend`'s.
#[test]
fn stage_compiler_compiles_itself() {
    // clang's optimiser takes a quarter of an hour over it.
    if selfhost::sample().1 != 1 {
        return;
    }
    let dir = Scratch::new("selfhost-native-bootstrap");
    let (first, second) = (selfhost::ASM.program("weirc"), dir.join("second"));
    let ir = compiled(&first, "weirc");
    link(&ir, &second);
    let again = compiled(&second, "weirc");
    if ir != again {
        let line = (ir.lines().zip(again.lines())).position(|(a, b)| a != b);
        panic!("the third stage's IR differs from the second's, first at line {line:?}");
    }
    for main in ["lex", "roundtrip"] {
        runs_as_weir_build(&dir, main, &compiled(&second, main));
    }
    let compile = dir.join("compile");
    link(&compiled(&second, "compile"), &compile);
    let theirs = selfhost_ir(&backend(), &dir, "lex");
    assert!(
        selfhost_ir(&compile, &dir, "lex") == theirs,
        "the backend it compiles makes other IR of the lexer"
    );
}

/// The backend compiled by itself is the backend: the first is `backend`'s, the second what the
/// first makes of the backend's own Core W, the third what the second makes; the second's and the
/// third's IR are one text.
#[test]
fn stage_backend_compiles_itself() {
    let dir = Scratch::new("selfhost-native-stage");
    let second_ir = selfhost_ir(&backend(), &dir, "compile");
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
