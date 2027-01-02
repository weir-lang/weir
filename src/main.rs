use std::io::Write;
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use std::process::ExitCode;
use std::str::FromStr;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};

use weir::Analysis;
use weir::cli::{self, BuildArgs, Command, CostFormat, FmtMode, Gate, IfaceMode, TestRunner};
use weir::coins::CoinPath;
use weir::diagnostics::{Layout, Scope};
use weir::doc::Target as DocTarget;
use weir::doc::lookup::Query as DocQuery;
use weir::exit::Exit;
use weir::interp::{ExploreBudget, Host, Limits, Progress, Rare, Snapshot, Steer, StopOn, Watch};
use weir::native::{ClaimMode, DebugInfo, Feature, LibraryKind, OptLevel, Remarks, Sanitizer};
use weir::package::{self, FetchMode, FsLoader, Packages};
use weir::por::Reduction;
use weir::query::Query;

/// glibc's allocator, tuned once by `main` for the threads a command runs its work on
/// (`Command::threads`): a heap grows 64 MiB at a time, where glibc would grow it by an
/// `mprotect` every few pages, and a command on one thread allocates from one arena, the main
/// one, as its command thread, spawned for its stack, would take an arena of its own. A command
/// on several threads (an exploration's jobs, a check's workers) keeps an arena per thread, as
/// one arena's lock would hold its threads up; `weir lsp` keeps glibc's default. Nothing where
/// glibc is not the libc.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
mod malloc {
    use std::ffi::c_int;

    /// A `mallopt(3)` parameter, numbered as glibc's `malloc.h` numbers it.
    #[derive(Clone, Copy)]
    #[repr(i32)]
    enum Param {
        /// `M_TOP_PAD`: what the heap grows by beyond the request that grows it.
        TopPad = -2,
        /// `M_ARENA_MAX`: how many arenas threads allocate from.
        ArenaMax = -8,
    }

    // SAFETY: the declaration is glibc's `int mallopt(int param, int value)` (`M_ARENA_MAX`
    // since glibc 2.10), which reads only its two integers, under the allocator's own lock:
    // every call is safe.
    unsafe extern "C" {
        safe fn mallopt(param: c_int, value: c_int) -> c_int;
    }

    fn set(param: Param, value: c_int) {
        // A refused value leaves glibc's default, which is only slower.
        let _ = mallopt(param as c_int, value);
    }

    /// Heaps grown 64 MiB at a time, and for `threads` of one a single arena, the main one.
    /// Called before the command thread starts (docs/state-machines.md M-Malloc).
    pub(super) fn tune(threads: usize) {
        if threads == 1 {
            set(Param::ArenaMax, 1);
        }
        set(Param::TopPad, 64 << 20);
    }
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
mod malloc {
    pub(super) fn tune(_threads: usize) {}
}

/// One command's help: what `weir --help` lists, `weir <name> --help` prints, a usage error
/// quotes and docs/commands.md repeats (tests/cli.rs `docs_repeat_each_usage`).
struct Help {
    name: &'static str,
    about: &'static str,
    usage: &'static str,
    /// Each option as written in `usage`, and what it does.
    options: &'static [(&'static str, &'static str)],
}

const UNCHECKED: (&str, &str) = (
    "--unchecked",
    "skip the checker: shows which monitor a rejection protects",
);
const DIR: (&str, &str) = (
    "--dir <path>[:<name>]",
    "give the program the host directory <path> as <name> (default <path>); repeatable",
);
const ARGS: (&str, &str) = ("-- args..", "the program's arguments");
const MAX_PATHS: (&str, &str) = ("--max-paths <n>", "the paths to run (default 100000)");
const WEAK: (&str, &str) = (
    "--weak <n>",
    "the weak-memory deviations one path may take: an atomic load reading an older store, a store placed before a later one (default 0)",
);
const TOTAL_FUEL: (&str, &str) = (
    "--total-fuel <n>",
    "what the paths spend together (default 1000000000)",
);
const JOBS: (&str, &str) = (
    "--jobs <n>",
    "the paths run at once (default: the machine's cores)",
);
const LAYOUT: (&str, &str) = (
    "--format human|short",
    "the diagnostics with their source lines (default), or a line each",
);

/// `Watch::every` before `--progress` or the terminal test set it.
const UNSET: u64 = u64::MAX;

/// What `weir explore` hears from outside its exploration: SIGINT and SIGTERM stop it between
/// two paths, and it prints what it reached (`catch_signals`); a progress line on stderr every
/// `--progress` seconds.
static WATCH: Watch = Watch {
    stop: AtomicI32::new(0),
    every: AtomicU64::new(UNSET),
    report: progress,
};

/// `weir explore`'s progress line.
fn progress(p: &Progress) {
    let (held, bytes) = p.held;
    eprintln!(
        "explore: {} paths in {} s, at most {} deviations on a path, {} inconclusive, {held} checkpoints held ({} MiB)",
        p.paths,
        p.elapsed.as_secs(),
        p.deviations,
        p.inconclusive,
        bytes.div_ceil(1 << 20)
    );
}

/// Has SIGINT and SIGTERM ask `weir explore`'s exploration to stop (`WATCH`), which then prints
/// what it reached and exits 128 plus the signal. The handler gives the signal its default
/// action back, so a second one ends the process at once.
#[cfg(unix)]
fn catch_signals() {
    unsafe extern "C" {
        // C's `signal(2)`: glibc's keeps the handler installed and restarts interrupted calls.
        fn signal(signum: i32, handler: usize) -> usize;
    }
    const SIG_DFL: usize = 0;
    extern "C" fn caught(signum: i32) {
        WATCH.stop.store(signum, Ordering::Relaxed);
        // SAFETY: `signal` is async-signal-safe (POSIX.1 signal-safety(7)).
        unsafe { signal(signum, SIG_DFL) };
    }
    for signum in [2, 15] {
        // SAFETY: `caught` only stores into an atomic and calls `signal`, which a signal handler
        // may do; it is installed before the exploration's threads start.
        unsafe { signal(signum, caught as extern "C" fn(i32) as usize) };
    }
}

#[cfg(not(unix))]
fn catch_signals() {}

const FORMAT: (&str, &str) = (
    "--format human|short|json",
    "the diagnostics with their source lines (default), a line each, or one JSON document",
);

/// What `--format` names: the diagnostics as text in a layout, or as one JSON document, which
/// only `weir check` and `weir elaborate` print.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Format {
    Human,
    Short,
    Json,
}

impl Format {
    fn parse(v: &str) -> Result<Format, String> {
        match v {
            "human" => Ok(Format::Human),
            "short" => Ok(Format::Short),
            "json" => Ok(Format::Json),
            v => Err(format!(
                "`--format` takes `human`, `short` or `json`, not `{v}`"
            )),
        }
    }

    /// The layout text diagnostics print in; `json`'s are the document's.
    fn layout(self) -> Layout {
        match self {
            Format::Short => Layout::Short,
            Format::Human | Format::Json => Layout::Human,
        }
    }
}

/// `args` without its `--format <value>`, and the format it names: where every command's
/// `--format` is read.
fn take_format(args: &[String]) -> Result<(Option<Format>, Vec<String>), String> {
    let mut format = None;
    let mut rest = Vec::with_capacity(args.len());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a != "--format" {
            rest.push(a.clone());
            continue;
        }
        let v = match it.next() {
            Some(v) if v.starts_with("--") => {
                return Err(format!("`--format` needs a value, not the option `{v}`"));
            }
            Some(v) => v,
            None => return Err("`--format` needs a value".into()),
        };
        format = Some(Format::parse(v)?);
    }
    Ok((format, rest))
}

/// Every command, in the order `weir --help` lists them.
const COMMANDS: &[Help] = &[
    Help {
        name: "check",
        about: "check a program: `ok` or its diagnostics",
        usage:
            "usage: weir check [--lib] [--explain <line>] [--format human|short] <file.w|file.weir>
       weir check [--lib] --format json <file.w|file.weir>",
        options: &[
            (
                "--lib",
                "check one module by its imports' `.iface`: it needs no `main`",
            ),
            (
                "--explain <line>",
                "print what the checker believed at <line>",
            ),
            FORMAT,
        ],
    },
    Help {
        name: "run",
        about: "check a program, then interpret it",
        usage: "usage: weir run [--unchecked] [--coins <i>,..] [--explain-path] [--trace-steps]
                [--max-fuel <n>] [--io-faults <n>] [--weak <n>] [--dir <path>[:<name>]]..
                [--format human|short] <file.w|file.weir> [-- args..]",
        options: &[
            UNCHECKED,
            (
                "--coins <i>,..",
                "replay a choice path, as `weir explore` prints it after `coin:`",
            ),
            (
                "--explain-path",
                "print what each rare answer of the path did, before the result",
            ),
            ("--trace-steps", "print each machine step on stderr"),
            ("--max-fuel <n>", "the run's fuel (default 100000000)"),
            (
                "--io-faults <n>",
                "the I/O failures the path's choices may inject (default 0)",
            ),
            WEAK,
            DIR,
            LAYOUT,
            ARGS,
        ],
    },
    Help {
        name: "test",
        about: "run each `#[test]` function and doc test of a file or a package",
        usage: "usage: weir test [--explore | --native] [--max-paths <n>] [--max-fuel <n>]
                 [--total-fuel <n>] [--jobs <n>] [--weak <n>] [--coins <test>=<i>,..]..
                 [--filter <text>].. [--dir <path>[:<name>]].. [--format human|short]
                 [<file.w|file.weir|dir>] [-- args..]",
        options: &[
            (
                "--explore",
                "explore every path of each `#[test]`; runs no doc test",
            ),
            (
                "--native",
                "build each `#[test]` as a native binary and run that; runs no doc test",
            ),
            MAX_PATHS,
            (
                "--max-fuel <n>",
                "each test run's or path's fuel (default 1000000)",
            ),
            TOTAL_FUEL,
            JOBS,
            WEAK,
            (
                "--coins <test>=<i>,..",
                "replay a choice path in the named `#[test]`; runs no doc test; repeatable",
            ),
            (
                "--filter <text>",
                "run only the tests whose name contains the text, a doc test's `item (file:line)`; repeatable",
            ),
            DIR,
            LAYOUT,
            ARGS,
        ],
    },
    Help {
        name: "explore",
        about: "run every coin and scheduler path of a program, counting each outcome",
        usage: "usage: weir explore [--unchecked] [--conform] [--stop-on-failure] [--max-paths <n>]
                    [--max-fuel <n>] [--total-fuel <n>] [--jobs <n>] [--io-faults <n>]
                    [--preemptions <n>] [--weak <n>] [--checkpoint-memory <MiB>]
                    [--progress <s>] [--reduction none|sleep-sets]
                    [--sample|--grow <seed> [--deviations <n>]]
                    [--dir <path>[:<name>]].. [--format human|short]
                    <file.w|file.weir> [-- args..]",
        options: &[
            UNCHECKED,
            (
                "--conform",
                "print each run step outside the check's run-order graph",
            ),
            (
                "--stop-on-failure",
                "stop at the first path that ends in a halt or an unwind, and print it",
            ),
            MAX_PATHS,
            ("--max-fuel <n>", "each path's fuel (default 1000000)"),
            TOTAL_FUEL,
            JOBS,
            (
                "--io-faults <n>",
                "the I/O failures one path's choices may inject (default 0)",
            ),
            (
                "--preemptions <n>",
                "the preemptions of one simulated thread by another one path may take (default 2)",
            ),
            WEAK,
            (
                "--checkpoint-memory <MiB>",
                "the run-state copies paths resume from, held at once (default 1024; 0: none)",
            ),
            (
                "--progress <s>",
                "a progress line on stderr every <s> seconds (default 10 on a terminal, else 0: none)",
            ),
            (
                "--reduction none|sleep-sets",
                "cut paths that only reorder commuting transitions (default none)",
            ),
            (
                "--sample <seed>",
                "run the default path, then paths drawn from <seed>, not every path",
            ),
            (
                "--grow <seed>",
                "as --sample, by generations: most paths grown from an earlier one's run",
            ),
            (
                "--deviations <n>",
                "with --sample or --grow: the most deviations a drawn path takes (default 3)",
            ),
            DIR,
            LAYOUT,
            ARGS,
        ],
    },
    Help {
        name: "build",
        about: "compile a program to a native binary",
        usage: "usage: weir build [-O[0|1|2|3|s|z]] [-g] [--remarks[=all]] [--target-cpu <cpu>]
                  [--target-feature +<f>|-<f>,..].. [--tsan] [--confine]
                  [--assume-claims | --check-claims] [--link-lib <name>].. [--emit-llvm]
                  [--instances] [--cost-report[=json]] [--manifest <path>]
                  [--lib shared|static [--header <path>]] [-o <out>]
                  [--format human|short] <file.w|file.weir>",
        options: &[
            (
                "-O[0|1|2|3|s|z]",
                "optimize at clang's level of that name, -O at its -O2; the last one given wins",
            ),
            ("-g", "DWARF line tables, in Weir lines"),
            (
                "--remarks[=all]",
                "above -O0: each loop the vectorizer met (=all: std's loops too)",
            ),
            ("--target-cpu <cpu>", "the CPU to compile for"),
            (
                "--target-feature +<f>|-<f>,..",
                "target features to turn on or off; repeatable",
            ),
            ("--tsan", "build with ThreadSanitizer"),
            (
                "--confine",
                "the kernel refuses what the program's root authority lacks (Linux: seccomp, Landlock)",
            ),
            (
                "--assume-claims",
                "also hand the optimiser each relation the checker proved (llvm.assume)",
            ),
            (
                "--check-claims",
                "test each fact the binary would assume, halting where one is false",
            ),
            (
                "--link-lib <name>",
                "link the library `lib<name>` for linked externs' symbols; repeatable",
            ),
            (
                "--emit-llvm",
                "write the LLVM IR text instead of a binary (stdout without -o)",
            ),
            ("--instances", "print every item's native instance count"),
            (
                "--cost-report[=json]",
                "print what each function instance costs: frames, allocations, bounds checks, copies",
            ),
            (
                "--manifest <path>",
                "also write the build's manifest: its root authority, trusted code and options",
            ),
            (
                "--lib shared|static",
                "a library of the program's `export \"C\" fn`s for a C host, not an executable",
            ),
            (
                "--header <path>",
                "with --lib: also write the library's C header",
            ),
            (
                "-o <out>",
                "the output file (default a.out; lib<name>.so or lib<name>.a of a library)",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "bind",
        about: "write C functions and constants as Core W, or check a program's externs against the headers",
        usage: "usage: weir bind [-I <dir>].. [-D <name>[=<value>]].. ([--row <atom>,..] [--sym <name>,..] [--const <name>,..] | --check <file.w|file.weir>) [--format human|short] <header>..",
        options: &[
            (
                "-I <dir>",
                "a directory clang searches for headers; repeatable",
            ),
            ("-D <name>[=<value>]", "a macro clang defines; repeatable"),
            (
                "--row <atom>,..",
                "declare each `--sym` extern with this row and no model: a foreign effect's authority",
            ),
            (
                "--sym <name>,..",
                "print each symbol's Core W declaration in ABI-plain types; repeatable",
            ),
            (
                "--const <name>,..",
                "print each integer macro or enumerator as a Core W `const`; repeatable",
            ),
            (
                "--check <file.w|file.weir>",
                "compare each linked extern of the file with the headers by ABI class",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "fmt",
        about: "print a surface file in the canonical layout, or check or rewrite several",
        usage: "usage: weir fmt [--check | --write] [--format human|short] <file.weir|dir>..",
        options: &[
            (
                "--check",
                "print a diff of each file that is not canonical and exit 6 when one is not",
            ),
            (
                "--write",
                "rewrite each file that is not canonical instead of printing it",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "elaborate",
        about: "print the Core W a surface program elaborates to",
        usage: "usage: weir elaborate [--reached] [--format human|short|json] <file.w|file.weir>",
        options: &[
            (
                "--reached",
                "print only the items `main` reaches (default: every item of the program's own files, called or not, and the std items they reach)",
            ),
            (
                "--format human|short|json",
                "the Core W text and the diagnostics with their source lines (default) or a line each, or the elaboration's diagnostics as JSON",
            ),
        ],
    },
    Help {
        name: "query",
        about: "print one fact of the check about an item or a position",
        usage: "usage: weir query type|row|envelope|summary|interface|residual|callers
                  <item|line:col> [--format human|short] <file.w|file.weir>",
        options: &[LAYOUT],
    },
    Help {
        name: "interface",
        about: "print, compare or commit the interfaces of a file's items",
        usage:
            "usage: weir interface [--check <file.iface> | --diff <base> | --since <rev>
                      | --blame <item> | --bless [--lib]] [--format human|short] <file.w|file.weir>",
        options: &[
            (
                "--check <file.iface>",
                "compare the `pub` items with a committed file; exit 6 when they differ",
            ),
            (
                "--diff <base>",
                "class each item against the file as a base tree has it; exit 6 when a `pub` item breaks callers",
            ),
            (
                "--since <rev>",
                "`--diff` against the file at a revision of its git repository",
            ),
            (
                "--blame <item>",
                "the commit that last moved the item's interface, and how",
            ),
            (
                "--bless",
                "rewrite the `.iface` files of the file's package",
            ),
            (
                "--lib",
                "with `--bless`: the file's own `.iface` alone, its imports read by theirs",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "doc",
        about: "look up an item of std or a section of the guides, or write an API reference",
        usage: "usage: weir doc <name>
       weir doc --search <word>..
       weir doc [--out <dir>] [--format human|short] [--std | <file.weir> | <dir>]",
        options: &[
            (
                "<name>",
                "one module, item or method of std (`std::map`, `HashMap::insert`), the sections of a guide (`reference`, `idioms`) or one of them (`reference:3.8`)",
            ),
            (
                "--search <word>..",
                "the names of the std items and guide sections the words are about",
            ),
            (
                "--out <dir>",
                "write Markdown and HTML pages to <dir> (default: Markdown on stdout)",
            ),
            ("--std", "document the embedded standard library"),
            LAYOUT,
        ],
    },
    Help {
        name: "fetch",
        about: "clone a package's git dependencies and write weir.lock",
        usage: "usage: weir fetch [--locked] [--format human|short] [<dir>]",
        options: &[
            (
                "--locked",
                "write nothing; exit 6 when weir.lock would change",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "explain",
        about: "print the statement of a rule a diagnostic names, and a program it rejects",
        usage: "usage: weir explain <rule> | --list",
        options: &[("--list", "every rule and its first sentence")],
    },
    Help {
        name: "kernel",
        about: "print a program as Kernel W JSON, for the Lean model",
        usage: "usage: weir kernel [--coverage] [--format human|short] <file.w|file.weir>",
        options: &[
            (
                "--coverage",
                "per function of the file, `inside` or what keeps it out; a total",
            ),
            LAYOUT,
        ],
    },
    Help {
        name: "lsp",
        about: "serve the language server over stdio",
        usage: "usage: weir lsp",
        options: &[],
    },
];

/// The command named `name`.
fn command(name: &str) -> Option<&'static Help> {
    COMMANDS.iter().find(|c| c.name == name)
}

/// `rows` as two columns, the first padded to its widest entry.
fn columns(rows: &[(&str, &str)]) -> String {
    let width = rows.iter().map(|(l, _)| l.len()).max().unwrap_or(0);
    (rows.iter())
        .map(|(l, r)| format!("  {l:width$}  {r}\n"))
        .collect()
}

/// `weir --help`, or `weir <command> --help`.
fn help(of: Option<&Help>) -> String {
    match of {
        None => {
            let mut rows: Vec<(&str, &str)> = COMMANDS.iter().map(|c| (c.name, c.about)).collect();
            rows.push(("help", "print this text (also `--help`, `-h`)"));
            format!(
                "weir: checker, interpreter and native compiler of the Weir language\n\n\
                 usage: weir <command> [<options>] [<file>]\n       weir --version\n\n\
                 commands:\n{}\n\
                 `weir <command> --help` describes a command and its options.\n",
                columns(&rows)
            )
        }
        Some(c) => {
            let options = match c.options {
                [] => String::new(),
                rows => format!("\noptions:\n{}", columns(rows)),
            };
            format!("weir {}: {}\n\n{}\n{options}", c.name, c.about, c.usage)
        }
    }
}

fn unknown_command(name: &str) -> String {
    format!("unknown command `{name}`")
}

/// Reports usage error `e` with the usage of the command it was given to, `name`, if it is one.
fn refuse(e: &str, name: Option<&str>) -> ExitCode {
    match name.and_then(command) {
        Some(c) => eprintln!("weir: {e}\n{}", c.usage),
        None => eprintln!("weir: {e}\nrun `weir --help` for the commands"),
    }
    Exit::Refused.into()
}

/// What `weir` was asked to do.
enum Invocation {
    /// `weir --version`.
    Version,
    /// `weir --help`, or a command's.
    Help(Option<&'static Help>),
    Lsp,
    /// `weir fetch`: the package directory and whether the lockfile may change.
    Fetch(String, FetchMode, Layout),
    /// `weir explain`: a rule's statement, or every rule's first sentence.
    Explain(cli::Explain),
    /// `weir doc`: what to document and the directory its pages go to (stdout without one).
    Doc(DocTarget, Option<String>, Layout),
    /// `weir doc` with a name or words to look up.
    Lookup(DocQuery),
    /// `weir fmt` (surface.md §14): prints one file, or checks or rewrites the files and
    /// directories named, a file's errors in the layout given.
    Fmt(FmtMode, Vec<String>, Layout),
    /// `weir bind`: what it reads from which headers.
    Bind(weir::bind::Request, Layout),
    /// A command over the program of the file at the path, with the directories `--dir` hands
    /// it, its diagnostics in the layout given; `true` checks it as a library, which needs no
    /// `main`.
    File(Command, bool, String, Vec<String>, Layout),
}

/// `flag`'s value `v` read as a `T`, else an error saying it takes `what`.
fn parsed<T: FromStr>(flag: &str, v: &str, what: &str) -> Result<T, String> {
    v.parse()
        .map_err(|_| format!("`{flag}` takes {what}, not `{v}`"))
}

/// A `--coins` path: the indices of its `true` answers (`coins::CoinPath`).
fn coin_path(v: &str) -> Result<CoinPath, String> {
    CoinPath::parse(v).map_err(|other| {
        format!(
            "`--coins` takes the increasing indices of the `true` answers (`7,13`), each pause's after a `p` (`p0`), not `{other}`"
        )
    })
}

/// `weir bind`'s arguments: `-I` and `-D` in order, the `--row` atoms, the names of every
/// `--sym` and `--const`, or the one `--check` file, then the headers.
fn bind_request(rest: &[String]) -> Result<weir::bind::Request, String> {
    let (mut includes, mut defines, mut headers) = (Vec::new(), Vec::new(), Vec::new());
    let (mut syms, mut consts, mut row): (Option<Vec<String>>, Option<Vec<String>>, _) =
        (None, None, None);
    let mut check: Option<String> = None;
    // A C identifier, as a `--const` name is spliced into the C clang reads, and a row atom.
    let ident = |n: &str| {
        n.chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let mut it = rest.iter();
    while let Some(a) = it.next() {
        let mut value = |flag: &str| match it.next() {
            Some(v) if !v.starts_with('-') => Ok(v.clone()),
            _ => Err(format!("`{flag}` needs a value")),
        };
        match a.as_str() {
            "-I" => includes.push(value(a)?),
            "-D" => defines.push(value(a)?),
            "--sym" => {
                let v = value(a)?;
                let names = v.split(',').map(str::trim);
                if names.clone().any(str::is_empty) {
                    return Err(format!("`--sym` takes symbol names, not `{v}`"));
                }
                syms.get_or_insert_default().extend(names.map(String::from));
            }
            "--const" => {
                let v = value(a)?;
                let names = v.split(',').map(str::trim);
                if !names.clone().all(ident) {
                    return Err(format!("`--const` takes C identifiers, not `{v}`"));
                }
                consts
                    .get_or_insert_default()
                    .extend(names.map(String::from));
            }
            "--row" if row.is_some() => return Err("`--row` given twice".into()),
            "--row" => {
                let v = value(a)?;
                let atoms: Vec<String> = v.split(',').map(|s| s.trim().to_string()).collect();
                if !atoms.iter().all(|s| ident(s)) {
                    return Err(format!("`--row` takes effect names, not `{v}`"));
                }
                row = Some(atoms);
            }
            "--check" if check.is_some() => return Err("`--check` given twice".into()),
            "--check" => check = Some(value(a)?),
            f if f.starts_with('-') => return Err(format!("`weir bind` has no option `{f}`")),
            h => headers.push(h.to_string()),
        }
    }
    let write = syms.is_some() || consts.is_some();
    let mode = match check {
        Some(_) if write || row.is_some() => {
            return Err("`--check` excludes `--sym`, `--const` and `--row`".into());
        }
        Some(path) => weir::bind::Mode::Check(path),
        None if row.is_some() && syms.is_none() => {
            return Err("`--row` declares the externs of `--sym`, and there is none".into());
        }
        None if write => weir::bind::Mode::Write(weir::bind::Layer {
            syms: syms.unwrap_or_default(),
            row: row.unwrap_or_default(),
            consts: consts.unwrap_or_default(),
        }),
        None => return Err("missing `--sym`, `--const` or `--check`".into()),
    };
    if headers.is_empty() {
        return Err("missing <header>".into());
    }
    Ok(weir::bind::Request {
        includes,
        defines,
        mode,
        headers,
    })
}

/// Reads the arguments into the command, each option matched against the command it belongs
/// to; what options exclude each other is judged once they are all read.
fn parse_args(args: &[String]) -> Result<Invocation, String> {
    let (name, rest) = args.split_first().ok_or("missing command")?;
    match name.as_str() {
        "help" | "--help" | "-h" => {
            return match rest {
                [] => Ok(Invocation::Help(None)),
                [c] => match command(c) {
                    Some(c) => Ok(Invocation::Help(Some(c))),
                    None => Err(unknown_command(c)),
                },
                [_, extra, ..] => Err(format!("unexpected argument `{extra}`")),
            };
        }
        "--version" | "-V" => {}
        _ => {
            let help = command(name).ok_or_else(|| unknown_command(name))?;
            if rest.iter().any(|a| a == "--help" || a == "-h") {
                return Ok(Invocation::Help(Some(help)));
            }
        }
    }
    // `--format` is read here, once, for every command; one that prints no diagnostics refuses it,
    // and only `weir check` and `weir elaborate` print them as one JSON document.
    let (format, rest) = take_format(rest)?;
    let rest = rest.as_slice();
    match (name.as_str(), format) {
        ("--version" | "-V" | "lsp" | "explain", Some(_)) => {
            return Err(format!("`weir {name}` has no option `--format`"));
        }
        ("check" | "elaborate", _) | (_, None | Some(Format::Human | Format::Short)) => {}
        (_, Some(Format::Json)) => {
            return Err(format!(
                "`--format json` lists the diagnostics of `weir check` and `weir elaborate`, not of `weir {name}`"
            ));
        }
    }
    let format = format.unwrap_or(Format::Human);
    let layout = format.layout();
    let fresh = Limits::default;
    // An exploration runs its paths on every core unless `--jobs` says otherwise.
    let budget = || ExploreBudget {
        jobs: std::thread::available_parallelism().map_or(1, NonZeroUsize::get),
        ..ExploreBudget::default()
    };
    let mut cmd = match name.as_str() {
        "--version" | "-V" => {
            return match rest {
                [] => Ok(Invocation::Version),
                [extra, ..] => Err(format!("unexpected argument `{extra}`")),
            };
        }
        "lsp" => {
            return match rest {
                [] => Ok(Invocation::Lsp),
                [extra, ..] => Err(format!("unexpected argument `{extra}`")),
            };
        }
        "explain" => {
            return match rest {
                [l] if l == "--list" => Ok(Invocation::Explain(cli::Explain::List)),
                [f, ..] if f.starts_with('-') => Err(format!("`weir explain` has no option `{f}`")),
                [rule] => Ok(Invocation::Explain(cli::Explain::Rule(rule.clone()))),
                [] => Err("missing <rule>".into()),
                [_, extra, ..] => Err(format!("unexpected argument `{extra}`")),
            };
        }
        "fetch" => {
            let mut mode = FetchMode::Update;
            let mut dir = None;
            for a in rest {
                match a.as_str() {
                    "--locked" => mode = FetchMode::Locked,
                    f if f.starts_with("--") => return Err(format!("unknown option `{f}`")),
                    d if dir.is_none() => dir = Some(d.to_string()),
                    extra => return Err(format!("unexpected argument `{extra}`")),
                }
            }
            return Ok(Invocation::Fetch(
                dir.unwrap_or_else(|| ".".into()),
                mode,
                layout,
            ));
        }
        "doc" if rest.first().is_some_and(|a| a == "--search") => {
            return match &rest[1..] {
                [] => Err("`--search` takes the words to look for".into()),
                words => Ok(Invocation::Lookup(DocQuery::Words(words.to_vec()))),
            };
        }
        "doc" => {
            let mut std = false;
            let mut out = None;
            let mut operand: Option<&String> = None;
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                match a.as_str() {
                    "--std" => std = true,
                    "--out" => {
                        let dir = it.next().ok_or("`--out` takes a directory")?;
                        out = Some(dir.clone());
                    }
                    f if f.starts_with("--") => {
                        return Err(format!("`weir doc` has no option `{f}`"));
                    }
                    _ if operand.is_none() => operand = Some(a),
                    extra => return Err(format!("unexpected argument `{extra}`")),
                }
            }
            let target = match (std, operand) {
                (true, Some(_)) => return Err("`--std` takes no file or package".into()),
                (true, None) => DocTarget::Std,
                (false, Some(p)) if p.ends_with(".weir") => DocTarget::File(p.into()),
                (false, Some(p)) if DocQuery::is_name(p) && !std::path::Path::new(p).exists() => {
                    return match out {
                        Some(_) => Err(format!("`--out` takes no name to look up, `{p}`")),
                        None => Ok(Invocation::Lookup(DocQuery::Name(p.clone()))),
                    };
                }
                (false, Some(p)) => DocTarget::Package(p.into()),
                (false, None) => DocTarget::Package(".".into()),
            };
            return Ok(Invocation::Doc(target, out, layout));
        }
        "bind" => return bind_request(rest).map(|req| Invocation::Bind(req, layout)),
        "check" => Some(Command::Check { explain: None }),
        "elaborate" => Some(Command::Elaborate { reached: false }),
        "run" => Some(Command::Run {
            gate: Gate::Checked,
            coins: CoinPath::default(),
            explain: false,
            trace: None,
            limits: Limits {
                fuel: Limits::RUN_FUEL,
                ..fresh()
            },
        }),
        "explore" => Some(Command::Explore {
            gate: Gate::Checked,
            budget: ExploreBudget {
                watch: Some(&WATCH),
                ..budget()
            },
            limits: fresh(),
            reduction: Reduction::None,
            conform: false,
            stop_on: StopOn::Violation,
        }),
        "test" => Some(Command::Test {
            runner: TestRunner::Run,
            budget: budget(),
            limits: fresh(),
            coins: Vec::new(),
            filter: Vec::new(),
        }),
        "kernel" => Some(Command::Kernel { coverage: false }),
        "interface" => Some(Command::Interface(IfaceMode::Print)),
        "build" => Some(Command::Build {
            args: BuildArgs::O0,
            emit_llvm: false,
            instances: false,
            cost: None,
            out: None,
            manifest: None,
            header: None,
        }),
        // `fmt`, `query` and an unknown command are read below.
        _ => None,
    };
    let mut path = None;
    let mut query = Vec::new();
    let mut fmt = FmtMode::Print;
    let mut fmt_paths = Vec::new();
    let mut lib = false;
    let mut dirs = Vec::new();
    // Two options that exclude each other, reported once every argument is read.
    let mut excluded = None;
    // `--deviations`, applied to `--sample`'s draws once every argument is read.
    let mut deviations: Option<NonZeroUsize> = None;
    let mut it = rest.iter();
    while let Some(a) = it.next() {
        // A flag's value is never another option: `--check --lib x.iface` names no file.
        let mut value = |flag: &str| match it.next() {
            Some(v) if v.starts_with("--") => {
                Err(format!("`{flag}` needs a value, not the option `{v}`"))
            }
            Some(v) => Ok(v),
            None => Err(format!("`{flag}` needs a value")),
        };
        match (name.as_str(), &mut cmd, a.as_str()) {
            (_, Some(Command::Check { explain }), "--explain") => {
                let line: NonZeroU32 = parsed(a, value(a)?, "a line number")?;
                *explain = Some(line.get());
            }
            (_, Some(Command::Kernel { coverage }), "--coverage") => *coverage = true,
            (_, Some(Command::Elaborate { reached }), "--reached") => *reached = true,
            ("check" | "interface", _, "--lib") => lib = true,
            (_, Some(Command::Run { gate, .. } | Command::Explore { gate, .. }), "--unchecked") => {
                *gate = Gate::Unchecked
            }
            (_, Some(Command::Run { coins, .. }), "--coins") => *coins = coin_path(value(a)?)?,
            (_, Some(Command::Test { coins, .. }), "--coins") => {
                let v = value(a)?;
                let (name, path) = v
                    .split_once('=')
                    .filter(|(n, _)| !n.trim().is_empty())
                    .ok_or(format!("`--coins` takes `<test>=<path>`, not `{v}`"))?;
                let name = name.trim();
                if coins.iter().any(|(n, _)| n == name) {
                    return Err(format!("`--coins` names test `{name}` twice"));
                }
                coins.push((name.to_string(), coin_path(path)?));
            }
            (_, Some(Command::Test { filter, .. }), "--filter") => filter.push(value(a)?.clone()),
            (_, Some(Command::Run { trace, .. }), "--trace-steps") => *trace = Some(u64::MAX),
            (_, Some(Command::Run { explain, .. }), "--explain-path") => *explain = true,
            (
                _,
                Some(Command::Run { .. } | Command::Explore { .. } | Command::Test { .. }),
                "--dir",
            ) => dirs.push(value(a)?.clone()),
            (_, Some(Command::Explore { conform, .. }), "--conform") => *conform = true,
            (_, Some(Command::Explore { stop_on, .. }), "--stop-on-failure") => {
                *stop_on = StopOn::Failure
            }
            (_, Some(Command::Explore { budget, .. }), "--sample" | "--grow") => {
                if budget.steer != Steer::Enumerate {
                    excluded = Some("`--sample` and `--grow` exclude each other");
                }
                let seed = parsed(a, value(a)?, "a seed (an unsigned 64-bit integer)")?;
                let deviations = Steer::DEVIATIONS;
                budget.steer = match a.as_str() {
                    "--sample" => Steer::Sample { seed, deviations },
                    _ => Steer::Grow { seed, deviations },
                }
            }
            (_, Some(Command::Explore { .. }), "--deviations") => {
                deviations = Some(parsed(a, value(a)?, "a positive count")?)
            }
            (_, Some(Command::Test { runner, .. }), "--explore" | "--native") => {
                let (this, other) = match a.as_str() {
                    "--explore" => (TestRunner::Explore, TestRunner::Native),
                    _ => (TestRunner::Native, TestRunner::Explore),
                };
                if *runner == other {
                    excluded = Some("`--explore` and `--native` exclude each other");
                }
                *runner = this;
            }
            (
                _,
                Some(Command::Explore { budget, .. } | Command::Test { budget, .. }),
                "--max-paths",
            ) => budget.paths = parsed::<NonZeroUsize>(a, value(a)?, "a positive count")?.get(),
            // One run's fuel: `run`'s, each path's of `explore`, each test's or path's of `test`.
            (
                _,
                Some(
                    Command::Run { limits, .. }
                    | Command::Explore { limits, .. }
                    | Command::Test { limits, .. },
                ),
                "--max-fuel",
            ) => limits.fuel = parsed::<NonZeroU64>(a, value(a)?, "a positive count")?.get(),
            // What the paths of an exploration spend together.
            (
                _,
                Some(Command::Explore { budget, .. } | Command::Test { budget, .. }),
                "--total-fuel",
            ) => budget.fuel = parsed::<NonZeroU64>(a, value(a)?, "a positive count")?.get(),
            (_, Some(Command::Explore { budget, .. } | Command::Test { budget, .. }), "--jobs") => {
                budget.jobs = parsed::<NonZeroUsize>(a, value(a)?, "a positive count")?.get()
            }
            (
                _,
                Some(Command::Run { limits, .. } | Command::Explore { limits, .. }),
                "--io-faults",
            ) => {
                *limits = limits.with(Rare::IoFaults, parsed(a, value(a)?, "a count")?);
            }
            (
                _,
                Some(
                    Command::Run { limits, .. }
                    | Command::Explore { limits, .. }
                    | Command::Test { limits, .. },
                ),
                "--weak",
            ) => {
                *limits = limits.with(Rare::Weak, parsed(a, value(a)?, "a count")?);
            }
            (_, Some(Command::Explore { limits, .. }), "--preemptions") => {
                *limits = limits.with(Rare::Preempt, parsed(a, value(a)?, "a count")?);
            }
            (_, Some(Command::Explore { budget, .. }), "--checkpoint-memory") => {
                let mib: usize = parsed(a, value(a)?, "a count of MiB")?;
                budget.checkpoint_bytes = mib.saturating_mul(1 << 20);
            }
            (_, Some(Command::Explore { .. }), "--progress") => {
                let secs: u64 = parsed(a, value(a)?, "a count of seconds")?;
                WATCH
                    .every
                    .store(secs.saturating_mul(1000), Ordering::Relaxed);
            }
            (_, Some(Command::Explore { reduction, .. }), "--reduction") => {
                *reduction = match value(a)?.as_str() {
                    "none" => Reduction::None,
                    "sleep-sets" => Reduction::SleepSets,
                    v => {
                        return Err(format!(
                            "`--reduction` takes `none` or `sleep-sets`, not `{v}`"
                        ));
                    }
                };
            }
            (
                _,
                Some(Command::Interface(mode)),
                "--check" | "--diff" | "--since" | "--blame" | "--bless",
            ) => {
                let next = match a.as_str() {
                    "--check" => IfaceMode::Check(value(a)?.clone()),
                    "--diff" => IfaceMode::Diff(value(a)?.clone()),
                    "--since" => IfaceMode::Since(value(a)?.clone()),
                    "--blame" => IfaceMode::Blame(value(a)?.clone()),
                    _ => IfaceMode::Bless { module: false },
                };
                if !matches!(mode, IfaceMode::Print)
                    && std::mem::discriminant(&*mode) != std::mem::discriminant(&next)
                {
                    excluded = Some(
                        "`--check`, `--diff`, `--since`, `--blame` and `--bless` exclude each other",
                    );
                }
                *mode = next;
            }
            (_, Some(Command::Build { args, .. }), flag) if flag.starts_with("-O") => {
                args.opt = OptLevel::from_flag(flag).ok_or_else(|| {
                    let levels = OptLevel::ALL.map(|l| format!("`{}`", l.flag())).join(", ");
                    format!("`weir build` has no optimisation level `{flag}`: `-O`, {levels}")
                })?;
            }
            (
                _,
                Some(Command::Build {
                    args,
                    emit_llvm,
                    instances,
                    cost,
                    out,
                    manifest,
                    header,
                }),
                flag @ ("--tsan" | "--confine" | "--assume-claims" | "--check-claims" | "-g"
                | "--remarks" | "--remarks=all" | "--target-cpu" | "--target-feature"
                | "--link-lib" | "--emit-llvm" | "--instances" | "--cost-report"
                | "--cost-report=json" | "--manifest" | "--lib" | "--header" | "-o"),
            ) => match flag {
                "--tsan" => args.sanitizer = Some(Sanitizer::Thread),
                "--confine" => args.confine = true,
                "--assume-claims" | "--check-claims" => {
                    let mode = match flag {
                        "--assume-claims" => ClaimMode::Assumed,
                        _ => ClaimMode::Checked,
                    };
                    if ![ClaimMode::Stated, mode].contains(&args.claims) {
                        excluded =
                            Some("`--assume-claims` and `--check-claims` exclude each other");
                    }
                    args.claims = mode;
                }
                "-g" => args.debug = DebugInfo::LineTables,
                "--remarks" => args.remarks = Remarks::On { std: false },
                "--remarks=all" => args.remarks = Remarks::On { std: true },
                "--target-cpu" => {
                    let v = value(a)?;
                    if v.is_empty() {
                        return Err("`--target-cpu` takes a CPU name".into());
                    }
                    if args.cpu.replace(v.clone()).is_some() {
                        return Err("`--target-cpu` given twice".into());
                    }
                }
                "--target-feature" => args.features.extend(Feature::parse_list(value(a)?)?),
                "--link-lib" => {
                    let v = value(a)?;
                    if v.is_empty() || v.starts_with('-') || v.contains(char::is_whitespace) {
                        return Err(format!("`--link-lib` takes a library name, not `{v}`"));
                    }
                    args.libs.push(v.clone());
                }
                "--emit-llvm" => *emit_llvm = true,
                "--instances" => *instances = true,
                "--cost-report" | "--cost-report=json" => {
                    let form = match flag {
                        "--cost-report" => CostFormat::Text,
                        _ => CostFormat::Json,
                    };
                    if cost.replace(form).is_some_and(|f| f != form) {
                        excluded =
                            Some("`--cost-report` and `--cost-report=json` exclude each other");
                    }
                }
                "--lib" => {
                    let v = value(a)?;
                    let kind = LibraryKind::from_name(v)
                        .ok_or_else(|| format!("`--lib` takes `shared` or `static`, not `{v}`"))?;
                    if args.library.replace(kind).is_some_and(|k| k != kind) {
                        excluded = Some("`--lib shared` and `--lib static` exclude each other");
                    }
                }
                "--header" => {
                    let v = value(a)?;
                    if header.replace(v.clone()).is_some() {
                        return Err("`--header` given twice".into());
                    }
                }
                "--manifest" => {
                    let v = value(a)?;
                    if manifest.replace(v.clone()).is_some() {
                        return Err("`--manifest` given twice".into());
                    }
                }
                _ => *out = Some(value(a)?.clone()),
            },
            ("fmt", _, "--check" | "--write") => {
                if fmt != FmtMode::Print {
                    return Err("`--check` and `--write` exclude each other".into());
                }
                fmt = match a.as_str() {
                    "--check" => FmtMode::Check,
                    _ => FmtMode::Write,
                };
            }
            ("build", _, flag)
                if matches!(
                    flag.split('=').next(),
                    Some("--whole" | "--parts" | "--parts-copy")
                ) =>
            {
                let name = flag.split_once('=').map_or(flag, |(name, _)| name);
                return Err(format!(
                    "`{name}` is an option of the `weir` written in Weir (docs/selfhosting.md); this one, in Rust, cuts a program by its size alone"
                ));
            }
            (_, _, flag) if flag.starts_with('-') && flag != "-" => {
                return Err(format!("`weir {name}` has no option `{flag}`"));
            }
            ("query", _, q) if query.len() < 2 => query.push(q),
            ("fmt", _, p) => fmt_paths.push(p.to_string()),
            (_, _, p) if path.is_none() => path = Some(p.to_string()),
            (_, _, p) => return Err(format!("unexpected argument `{p}`")),
        }
    }
    if name == "fmt" {
        return match fmt_paths.is_empty() {
            true => Err("missing <file>".into()),
            false => Ok(Invocation::Fmt(fmt, fmt_paths, layout)),
        };
    }
    // `weir test` alone runs the tests of the package at or above the working directory.
    let path = match (path, &cmd) {
        (None, Some(Command::Test { .. })) => ".".to_string(),
        (path, _) => path.ok_or("missing <file>")?,
    };
    if let Some(e) = excluded {
        return Err(e.into());
    }
    match &mut cmd {
        Some(Command::Interface(IfaceMode::Bless { module })) => *module = lib,
        Some(Command::Interface(_)) if lib => {
            return Err(
                "`weir interface` reads any file as a library: `--lib` goes with `--bless`, for the file's own `.iface` alone".into(),
            );
        }
        _ => {}
    }
    if let Some(Command::Explore {
        budget,
        reduction,
        conform,
        ..
    }) = &mut cmd
    {
        match (&mut budget.steer, deviations) {
            (Steer::Enumerate, Some(_)) => {
                return Err("`--deviations` needs `--sample` or `--grow`".into());
            }
            (Steer::Sample { deviations: d, .. } | Steer::Grow { deviations: d, .. }, Some(n)) => {
                *d = n.get()
            }
            (_, None) => {}
        }
        if budget.steer != Steer::Enumerate && (*reduction == Reduction::SleepSets || *conform) {
            return Err(
                "`--sample` and `--grow` exclude `--reduction sleep-sets` and `--conform`, which run every path in order".into(),
            );
        }
    }
    let cmd = match (name.as_str(), cmd) {
        (_, Some(Command::Check { explain: None })) if format == Format::Json => {
            Command::Diagnostics(Scope::Check)
        }
        (_, Some(Command::Check { .. })) if format == Format::Json => {
            return Err("`--format json` does not combine with `--explain`".into());
        }
        (_, Some(Command::Elaborate { reached: true })) if format == Format::Json => {
            return Err("`--format json` does not combine with `--reached`".into());
        }
        (_, Some(Command::Elaborate { .. })) if format == Format::Json => {
            Command::Diagnostics(Scope::Elaboration)
        }
        ("query", _) => match query.as_slice() {
            [kind, target] => Command::Query(Query::parse(kind, target)?),
            _ => return Err("`weir query` takes <kind> <target> <file>".into()),
        },
        // An exploration runs every path: there is no one path to replay.
        (
            _,
            Some(Command::Test {
                runner: TestRunner::Explore,
                coins,
                ..
            }),
        ) if !coins.is_empty() => return Err("`--explore` and `--coins` exclude each other".into()),
        (_, Some(Command::Build { args, .. }))
            if args.remarks != Remarks::Off && !args.opt.optimising() =>
        {
            return Err(
                "`--remarks` reports LLVM's loop vectorizer and inliner, which do not run at `-O0`"
                    .into(),
            );
        }
        (
            _,
            Some(Command::Build {
                args,
                emit_llvm: true,
                ..
            }),
        ) if args.remarks != Remarks::Off || args.cpu.is_some() || !args.features.is_empty() => {
            return Err("`--remarks`, `--target-cpu` and `--target-feature` choose how clang compiles, which `--emit-llvm` does not run".into());
        }
        (
            _,
            Some(Command::Build {
                emit_llvm: true,
                manifest: Some(_),
                ..
            }),
        ) => {
            return Err(
                "`--manifest` describes a binary, which `--emit-llvm` does not build".into(),
            );
        }
        (
            _,
            Some(Command::Build {
                emit_llvm: true,
                cost: Some(_),
                out: None,
                ..
            }),
        ) => {
            return Err(
                "`--cost-report` prints on stdout, where `--emit-llvm` without `-o` writes the IR"
                    .into(),
            );
        }
        (_, Some(Command::Build { args, .. })) if args.confine && args.sanitizer.is_some() => {
            return Err("`--confine` and `--tsan` exclude each other: ThreadSanitizer's runtime is not vetted under the confinement's system call filter".into());
        }
        (_, Some(Command::Build { args, .. }))
            if args.confine && !weir::native::confine::SUPPORTED =>
        {
            return Err(weir::native::confine::UNSUPPORTED.into());
        }
        (_, Some(Command::Build { args, header, .. }))
            if args.library.is_none() && header.is_some() =>
        {
            return Err("`--header` is of the library `--lib` makes".into());
        }
        (_, Some(Command::Build { args, .. })) if args.library.is_some() && args.confine => {
            return Err("`--lib` and `--confine` exclude each other: a process is confined whole, and the library's is its host's".into());
        }
        (_, Some(Command::Build { args, .. }))
            if args.library.is_some() && !weir::native::library::SUPPORTED =>
        {
            return Err(weir::native::library::UNSUPPORTED.into());
        }
        (
            _,
            Some(Command::Build {
                emit_llvm: true,
                header: Some(_),
                ..
            }),
        ) => {
            return Err("`--header` is of a library, which `--emit-llvm` does not make".into());
        }
        (_, Some(cmd)) => cmd,
        (other, None) => return Err(unknown_command(other)),
    };
    // A test file needs no `main` (systems.md §13.1), nor do the interfaces of a file's `pub`
    // items (decision 4213), nor a library.
    let lib = lib
        || matches!(cmd, Command::Test { .. } | Command::Interface(_))
        || matches!(&cmd, Command::Build { args, .. } if args.library.is_some());
    Ok(Invocation::File(cmd, lib, path, dirs, layout))
}

/// The host of this process's one run, set once before it starts.
static HOST: std::sync::OnceLock<Host> = std::sync::OnceLock::new();

/// The program arguments of this process's one run, set once before it starts.
static PROGRAM_ARGS: std::sync::OnceLock<Vec<Vec<u8>>> = std::sync::OnceLock::new();

/// A `--dir <path>[:<name>]` operand: the name after the last `:`, else the path as written; the
/// path must name a directory, kept absolute so the run reaches it whatever it resolves later.
fn preopen(spec: &str) -> Result<(Vec<u8>, std::path::PathBuf), String> {
    let (path, name) = match spec.rsplit_once(':') {
        Some((p, n)) => (p, n),
        None => (spec, spec),
    };
    if path.is_empty() || name.is_empty() {
        return Err(format!("`--dir` takes <path>[:<name>], not `{spec}`"));
    }
    let abs = std::fs::canonicalize(path).map_err(|e| format!("`--dir {spec}`: {path}: {e}"))?;
    if !abs.is_dir() {
        return Err(format!("`--dir {spec}`: {path} is not a directory"));
    }
    Ok((name.as_bytes().to_vec(), abs))
}

/// The directory part of path `p`, a prefix of it, empty for a bare name: what precedes its last
/// component, or the whole path where that is `.` or `..` or the path is slashes alone. Trailing
/// slashes are no part of it. `std::fs::named` and rt_dev.c's `directory_part` split alike.
fn directory_part(p: &[u8]) -> &[u8] {
    let trim = |p: &[u8]| {
        p.iter()
            .rposition(|&b| b != b'/')
            .map_or(p.len().min(1), |i| i + 1)
    };
    let whole = &p[..trim(p)];
    let at = whole.iter().rposition(|&b| b == b'/').map_or(0, |i| i + 1);
    match &whole[at..] {
        b"" | b"." | b".." => whole,
        _ => &whole[..trim(&whole[..at])],
    }
}

/// The host path `p`'s bytes name.
#[cfg(unix)]
fn os_path(p: &[u8]) -> std::path::PathBuf {
    let s: &std::ffi::OsStr = std::os::unix::ffi::OsStrExt::from_bytes(p);
    s.into()
}

/// Elsewhere a path is text: `p` as UTF-8, a bad sequence replaced.
#[cfg(not(unix))]
fn os_path(p: &[u8]) -> std::path::PathBuf {
    String::from_utf8_lossy(p).into_owned().into()
}

/// An argument or environment string as the program reads it: its bytes.
#[cfg(unix)]
fn os_bytes(s: std::ffi::OsString) -> Vec<u8> {
    std::os::unix::ffi::OsStringExt::into_vec(s)
}

/// Elsewhere a host string is no byte string: its UTF-8, an unpaired surrogate replaced.
#[cfg(not(unix))]
fn os_bytes(s: std::ffi::OsString) -> Vec<u8> {
    s.to_string_lossy().into_owned().into_bytes()
}

/// The host `weir run`, `weir explore` and `weir test` give the interpreter (systems.md §11.13):
/// the environment as the process started with it (a snapshot: no op writes it), the working
/// directory, whose files `weir run` reaches themselves and `weir explore` and `weir test`
/// through an overlay over their snapshot, so each path and each test starts from the same files
/// and none writes the host, and the directories `--dir` hands it by name (R-Path clause 3),
/// reached the same way; and the program's arguments. A command that runs no program takes no
/// arguments. Under `WEIR_DEVICE=sim` the run is the simulated world instead, as a native
/// binary's is (decisions 4146, 4186): no host, so an empty file tree, no variables and no
/// preopened directory, whatever `--dir` says; the playground's world. The arguments reach the
/// program in both worlds (decision 5398).
fn give_host(
    cmd: &mut Command,
    path: &str,
    args: Vec<Vec<u8>>,
    specs: &[String],
) -> Result<(), String> {
    let (limits, overlay) = match cmd {
        Command::Run { limits, .. } => (limits, false),
        Command::Explore { limits, .. } | Command::Test { limits, .. } => (limits, true),
        _ if args.is_empty() => return Ok(()),
        _ => {
            return Err(
                "`--` passes program arguments to `weir run`, `weir explore` and `weir test` only"
                    .into(),
            );
        }
    };
    limits.args = PROGRAM_ARGS.get_or_init(|| args);
    // The features the root's `Cpu` answers present, in either world (decision 9462).
    limits.cpu = weir::prelude::CpuSet::from_env()?;
    if std::env::var_os("WEIR_DEVICE").is_some_and(|d| d == "sim") {
        return Ok(());
    }
    let cwd = std::env::current_dir().map_err(|e| format!("the working directory: {e}"))?;
    let vars = (std::env::vars_os())
        .map(|(k, v)| (os_bytes(k), os_bytes(v)))
        .collect();
    let mut dirs: Vec<(Vec<u8>, std::path::PathBuf)> = Vec::with_capacity(specs.len());
    for spec in specs {
        let (name, path) = preopen(spec)?;
        if dirs.iter().any(|(n, _)| *n == name) {
            return Err(format!(
                "`--dir` names `{}` twice",
                String::from_utf8_lossy(&name)
            ));
        }
        dirs.push((name, path));
    }
    // Each path an argument names, or gives after its first `=`, hands its directory part. The
    // `op_preopen` of one that is no directory is `ENOENT`, of a name no argument gives `EACCES`.
    let mut missing: Vec<Vec<u8>> = Vec::new();
    for arg in limits.args {
        let value = arg.iter().position(|&b| b == b'=').map(|i| &arg[i + 1..]);
        for part in [Some(&arg[..]), value].into_iter().flatten() {
            let name = directory_part(part);
            if name.is_empty() || dirs.iter().any(|(n, _)| n == name) {
                continue;
            }
            match std::fs::canonicalize(os_path(name)) {
                Ok(abs) if abs.is_dir() => dirs.push((name.to_vec(), abs)),
                _ => missing.push(name.to_vec()),
            }
        }
    }
    limits.world = Some(HOST.get_or_init(|| Host {
        vars,
        program: path.as_bytes().to_vec(),
        cwd,
        dirs,
        missing,
        overlay: overlay.then(Snapshot::default),
    }));
    Ok(())
}

/// The loader runs constructors before Rust replaces the inherited disposition with SIG_IGN.
#[cfg(any(target_os = "macos", all(target_os = "linux", target_env = "gnu")))]
static SIGPIPE_IGNORED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[cfg(any(target_os = "macos", all(target_os = "linux", target_env = "gnu")))]
#[used]
#[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array"))]
#[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,__mod_init_func"))]
static READ_SIGPIPE: extern "C" fn() = {
    extern "C" fn read_sigpipe() {
        unsafe extern "C" {
            // C's `signal(2)`.
            fn signal(signum: i32, handler: usize) -> usize;
        }
        const SIGPIPE: i32 = 13;
        const SIG_IGN: usize = 1;
        // SAFETY: one thread runs constructors; the disposition is put back as it was.
        let old = unsafe {
            let old = signal(SIGPIPE, SIG_IGN);
            signal(SIGPIPE, old);
            old
        };
        SIGPIPE_IGNORED.store(old == SIG_IGN, Ordering::Relaxed);
    }
    read_sigpipe
};

fn main() -> ExitCode {
    std::panic::set_hook(Box::new(report_internal_error));
    #[cfg(any(target_os = "macos", all(target_os = "linux", target_env = "gnu")))]
    if SIGPIPE_IGNORED.load(Ordering::Relaxed) {
        cli::sigpipe_ignored_at_start();
    }
    // Weir's own arguments are text; what follows `--` is the program's, as bytes.
    let mut all: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let program = match all.iter().position(|a| a == "--") {
        Some(i) => all.split_off(i).into_iter().skip(1).map(os_bytes).collect(),
        None => Vec::new(),
    };
    let args: Result<Vec<String>, _> = all.into_iter().map(|a| a.into_string()).collect();
    let args = match args {
        Ok(args) => args,
        Err(a) => {
            let e = format!("argument `{}` is not UTF-8", a.to_string_lossy());
            return refuse(&e, None);
        }
    };
    let name = args.first().map(String::as_str);
    let (cmd, lib, path, layout) = match parse_args(&args) {
        Ok(Invocation::Version) => {
            println!("{}", cli::version());
            return ExitCode::SUCCESS;
        }
        Ok(Invocation::Help(of)) => {
            print!("{}", help(of));
            return ExitCode::SUCCESS;
        }
        // Exit 1 when the client exited without `shutdown`.
        Ok(Invocation::Lsp) => {
            return match weir::lsp::serve() {
                true => ExitCode::SUCCESS,
                false => ExitCode::FAILURE,
            };
        }
        Ok(Invocation::Fetch(dir, mode, layout)) => {
            let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
            return cli::fetch(std::path::Path::new(&dir), mode, layout, out, err).into();
        }
        Ok(Invocation::Explain(what)) => {
            let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
            return cli::explain(&what, out, err).into();
        }
        Ok(Invocation::Doc(..) | Invocation::Lookup(_)) if !program.is_empty() => {
            return refuse("`weir doc` takes no program arguments", name);
        }
        Ok(Invocation::Doc(target, dir, layout)) => {
            // Elaboration recurses as deep as the program nests: the worker's stack.
            let worker = std::thread::Builder::new()
                .name("weir".into())
                .stack_size(weir::STACK_BYTES)
                .spawn(move || {
                    let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
                    let dir = dir.as_deref().map(std::path::Path::new);
                    cli::doc(&target, dir, &FsLoader, layout, out, err)
                })
                .expect("spawn worker thread");
            return worker.join().unwrap_or(Exit::Internal).into();
        }
        Ok(Invocation::Lookup(query)) => {
            // The parser recurses as deep as a module nests: the worker's stack.
            let worker = std::thread::Builder::new()
                .name("weir".into())
                .stack_size(weir::STACK_BYTES)
                .spawn(move || {
                    let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
                    cli::doc_lookup(&query, out, err)
                })
                .expect("spawn worker thread");
            return worker.join().unwrap_or(Exit::Internal).into();
        }
        Ok(Invocation::Fmt(..)) if !program.is_empty() => {
            return refuse("`weir fmt` takes no program arguments", name);
        }
        Ok(Invocation::Fmt(FmtMode::Print, paths, _))
            if paths.len() > 1 || std::path::Path::new(&paths[0]).is_dir() =>
        {
            return refuse(
                "a directory or several paths need `--check` or `--write`",
                name,
            );
        }
        Ok(Invocation::Fmt(mode, paths, layout)) => {
            // The parser recurses as deep as the file nests: the worker's stack.
            let worker = std::thread::Builder::new()
                .name("weir".into())
                .stack_size(weir::STACK_BYTES)
                .spawn(move || {
                    let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
                    cli::fmt_paths(&paths, mode, layout, out, err)
                })
                .expect("spawn worker thread");
            return worker.join().unwrap_or(Exit::Internal).into();
        }
        Ok(Invocation::Bind(..)) if !program.is_empty() => {
            return refuse("`weir bind` takes no program arguments", name);
        }
        Ok(Invocation::Bind(req, layout)) => {
            // Elaborating `--check`'s file recurses as deep as it nests: the worker's stack.
            let worker = std::thread::Builder::new()
                .name("weir".into())
                .stack_size(weir::STACK_BYTES)
                .spawn(move || {
                    let (out, err) = (&mut std::io::stdout().lock(), &mut std::io::stderr().lock());
                    cli::bind(&req, layout, out, err)
                })
                .expect("spawn worker thread");
            return worker.join().unwrap_or(Exit::Internal).into();
        }
        Ok(Invocation::File(mut cmd, lib, path, dirs, layout)) => {
            if let Err(e) = give_host(&mut cmd, &path, program, &dirs) {
                return refuse(&e, name);
            }
            (cmd, lib, path, layout)
        }
        Err(e) => return refuse(&e, name),
    };
    if let Command::Explore { .. } = cmd {
        catch_signals();
        // Unless `--progress` said, a progress line every 10 s on a terminal, else none.
        let every = match std::io::IsTerminal::is_terminal(&std::io::stderr()) {
            true => 10_000,
            false => 0,
        };
        let (unset, order) = (UNSET, Ordering::Relaxed);
        let _ = WATCH.every.compare_exchange(unset, every, order, order);
    }
    // `weir test <dir>`: every module of the package at or above `dir`, from an entry at its root.
    let read = match &cmd {
        Command::Test { .. } if std::path::Path::new(&path).is_dir() => {
            package::whole(std::path::Path::new(&path), "test", &FsLoader)
                .map(|(entry, src)| (entry.to_string_lossy().into_owned(), src))
        }
        _ => (std::fs::read_to_string(&path))
            .map(|src| (path.clone(), src))
            .map_err(|e| format!("{path}: {e}")),
    };
    let (path, src) = match read {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return Exit::Refused.into();
        }
    };
    malloc::tune(cmd.threads());
    let worker = std::thread::Builder::new()
        .name("weir".into())
        .stack_size(weir::STACK_BYTES)
        .spawn(move || -> Exit {
            let out = &mut std::io::stdout().lock();
            // A traced run writes a line per step. Stderr stays unlocked between flushes: the
            // panic hook writes to it from whichever thread panicked (an `explore` worker's).
            let err = &mut std::io::BufWriter::new(std::io::stderr());
            let opts = cmd.load_options(lib);
            let an = match &cmd {
                Command::Interface(IfaceMode::Bless { module: true }) => {
                    package::load_to_bless(&path, &src, &FsLoader, opts)
                }
                _ if cmd.keeps_check() => Analysis::load_kept(&path, &src, &FsLoader, opts),
                _ => Analysis::load(&path, &src, &FsLoader, opts),
            };
            // Each loaded file's package, from its own directory up (decision 571).
            let status = match Packages::of(&an) {
                Ok(packages) => cli::run(&an, &packages, &cmd, layout, out, err),
                Err(e) => {
                    let _ = writeln!(err, "{e}");
                    Exit::Refused
                }
            };
            cli::conclude(status, an, out, err)
        })
        .expect("spawn worker thread");
    // The worker ends the process (`cli::conclude`) unless it panicked, which the hook reported.
    worker.join().unwrap_or(Exit::Internal).into()
}

/// The panic hook: a panic is weir's bug, never the program's, and the message says so. The
/// command then exits `Exit::Internal`; `weir lsp` reports a panic it catches to the client and
/// goes on serving (`lsp::guarded`).
fn report_internal_error(info: &std::panic::PanicHookInfo<'_>) {
    let msg = weir::panic_message(info.payload());
    let at = info
        .location()
        .map(|l| format!(" at {l}"))
        .unwrap_or_default();
    eprintln!("weir: internal error{at}: {msg}\n{}", weir::BUG_NOTE);
    let trace = std::backtrace::Backtrace::capture();
    if trace.status() == std::backtrace::BacktraceStatus::Captured {
        eprintln!("{trace}");
    }
}
