//! Corpus, examples and docs/core-examples.md access, and the case harness pieces shared by the
//! integration tests (and, through `#[path]`, the AFL target in `fuzz/`).
#![allow(dead_code)] // each test crate uses a subset

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, LazyLock, Mutex, Once};
use std::time::{Duration, Instant};

use weir::conform::Walk;
use weir::diagnostics::Code;
use weir::interp::{
    self, Exploration, ExploreBudget, Limit, Limits, Monitor, Outcome, Rare, RunResult, StopReason,
};
use weir::por::Reduction;
use weir::syntax::{FileId, SourceMap, Span};

pub mod fmt;
pub mod incremental;
pub mod unused;
pub mod walk;

/// Paths a corpus or surface case explores; a case with more `coin()` paths fails rather than
/// pass unexplored.
pub const MAX_PATHS: usize = 1024;

/// What a corpus or surface case's exploration may spend: `MAX_PATHS` paths, and the fuel
/// `weir explore` allows.
pub fn budget() -> ExploreBudget {
    ExploreBudget::paths(MAX_PATHS)
}

/// Deep corpus programs recurse deeply in the checker and interpreter; they run on this stack.
const STACK: usize = weir::STACK_BYTES;

/// The span lies in a Core W program's user file; a surface program's entry file is
/// `FileId::ENTRY`, of which this is false.
pub fn user(span: Span) -> bool {
    span.file == FileId::USER
}

/// The number in environment variable `key`, if it is set and parses.
pub fn env_num(key: &str) -> Option<u64> {
    std::env::var(key).ok()?.parse().ok()
}

/// splitmix64: the seeded randomness of the generator, the mutation fuzzer and the metamorphic
/// reorderings.
#[derive(Clone)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform in `0..n` (`0` when `n` is 0).
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }

    /// True with probability `percent`/100.
    pub fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }

    pub fn pick<'a, T>(&mut self, v: &'a [T]) -> Option<&'a T> {
        (!v.is_empty()).then(|| &v[self.below(v.len())])
    }
}

/// The opt-out for a host without io_uring: real-backend tests then skip its runs.
pub const ALLOW_NO_URING: &str = "WEIR_ALLOW_NO_URING";
/// The opt-out for a clang that cannot link `-fsanitize=thread`: the TSan tests then skip.
pub const ALLOW_NO_TSAN: &str = "WEIR_ALLOW_NO_TSAN";
/// The opt-out for a host whose user systemd manager makes no memory-limited scope
/// (`systemd-run --user --scope`): the native map tests run in one then skip.
pub const ALLOW_NO_USER_SCOPES: &str = "WEIR_ALLOW_NO_USER_SCOPES";

/// A test this host cannot run because `missing`: a skip, noted on stderr, when opt-out `var` is
/// `1`; otherwise the test fails saying so, so a skip is never silent.
pub fn skip_or_fail(var: &str, missing: &str) {
    if std::env::var_os(var).is_some_and(|v| v == "1") {
        eprintln!("skipping: {missing} ({var}=1)");
    } else {
        panic!("{missing}; set {var}=1 to skip this instead");
    }
}

/// Whether the kernel refuses io_uring as `rt_dev.c`'s `ensure()` takes it (`io_uring_setup`
/// fails `EPERM`, as under `kernel.io_uring_disabled` or a container's seccomp filter, or
/// `ENOSYS`), probed directly: since decision 576 a forced `uring` shows a refusal only as op
/// errors or an attach halt, which a test cannot tell from a backend bug.
pub fn uring_refused() -> bool {
    static REFUSED: std::sync::LazyLock<bool> = std::sync::LazyLock::new(probe_uring_refused);
    *REFUSED
}

#[cfg(target_os = "linux")]
fn probe_uring_refused() -> bool {
    use std::ffi::{c_int, c_long};
    unsafe extern "C" {
        fn syscall(n: c_long, ...) -> c_long;
        fn close(fd: c_int) -> c_int;
    }
    // `__NR_io_uring_setup` on every architecture (the unified syscall table since Linux 5.1).
    const IO_URING_SETUP: c_long = 425;
    // `struct io_uring_params`, zeroed: no flags.
    let mut params = [0u8; 120];
    // SAFETY: `params` is a writable `io_uring_params`-sized buffer; the ring fd is closed at once.
    let fd = unsafe { syscall(IO_URING_SETUP, 1 as c_long, params.as_mut_ptr()) };
    if fd >= 0 {
        unsafe { close(fd as c_int) };
        return false;
    }
    matches!(io::Error::last_os_error().raw_os_error(), Some(1 | 38)) // EPERM, ENOSYS
}

#[cfg(not(target_os = "linux"))]
fn probe_uring_refused() -> bool {
    true
}

/// A scratch directory under the system temp dir, removed on drop: made fresh as
/// `weir-<tag>-<pid>-<random>` by `create_dir` with mode 0700 (another name on `EEXIST`), so a
/// directory another user planted at a predictable name is never used (as `src/native/files.rs`).
pub struct Scratch(PathBuf);

impl Scratch {
    pub fn new(tag: &str) -> Scratch {
        use std::hash::{BuildHasher, RandomState};
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let mut b = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut b, 0o700);
        for _ in 0..16 {
            let n = SEQ.fetch_add(1, Ordering::Relaxed);
            let r = RandomState::new().hash_one((n, std::time::SystemTime::now()));
            let dir =
                std::env::temp_dir().join(format!("weir-{tag}-{}-{r:016x}", std::process::id()));
            match b.create(&dir) {
                Ok(()) => return Scratch(dir),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => panic!("scratch dir {}: {e}", dir.display()),
            }
        }
        panic!(
            "scratch dir: 16 names under {} taken",
            std::env::temp_dir().display()
        );
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn join(&self, p: impl AsRef<Path>) -> PathBuf {
        self.0.join(p)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The `.w` case files of `root/dir`, sorted.
pub fn case_files(root: &Path, dir: &str) -> Vec<PathBuf> {
    case_files_ext(root, dir, "w")
}

/// The `.<ext>` files of `root/dir`, sorted.
pub fn case_files_ext(root: &Path, dir: &str, ext: &str) -> Vec<PathBuf> {
    built_here(root);
    let Ok(rd) = std::fs::read_dir(root.join(dir)) else {
        return Vec::new();
    };
    let mut files: Vec<_> = rd
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == ext))
        .collect();
    files.sort();
    files
}

/// Every `.weir` and `.w` file under `dir`, recursively, sorted.
pub fn programs_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.map(|e| e.expect("entry").path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            programs_under(&p, out);
        } else if p.extension().is_some_and(|x| x == "weir" || x == "w") {
            out.push(p);
        }
    }
}

/// The case file `root/<name>` when `name` is `dir/<file>.<ext>` for one of `dirs` and it is a
/// file there: what `case_files_ext` would have listed under that name, found without listing
/// the directory.
pub fn case_file(root: &Path, dirs: &[&str], name: &str, ext: &str) -> Option<PathBuf> {
    built_here(root);
    let (dir, file) = name.split_once('/')?;
    let path = root.join(dir).join(file);
    (dirs.contains(&dir)
        && !file.contains('/')
        && Path::new(file).extension().is_some_and(|x| x == ext)
        && path.is_file())
    .then_some(path)
}

/// A test binary copied in with another checkout's target/ still names that checkout as its
/// root, while cargo runs it from this one (docs/agent/rules.md 24): refused when it reads cases
/// under `root`.
fn built_here(root: &Path) {
    let built = Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Ok(here) = std::env::current_dir()
        && root.starts_with(built)
    {
        assert!(
            here == built,
            "this test binary was built in {} but runs in {}: target/ came from another checkout; delete it and rebuild (docs/agent/rules.md 24)",
            built.display(),
            here.display()
        );
    }
}

/// The Core W (`w`) or surface (`weir`) programs of `examples/` and `tests/examples-extra/`,
/// sorted within each directory; the surface ones include the foreign-effect programs of
/// `examples/ffi/`, the library of `examples/embed/` and the landing page's samples
/// (`playground/landing/`). `examples/pkg/` is a package tree, checked by its own test.
pub fn example_files(ext: &str) -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dirs: &[&str] = match ext {
        "w" => &["examples/core", "tests/examples-extra"],
        _ => &[
            "examples",
            "examples/archive",
            "examples/bugs",
            "examples/build",
            "examples/http",
            "examples/bank",
            "examples/kvstore",
            "examples/durable",
            "examples/find",
            "examples/git",
            "examples/markdown",
            "examples/raft",
            "examples/redis",
            "examples/ffi/sqlite",
            "examples/embed",
            "examples/sql",
            "tests/sql",
            "playground/landing",
            "tests/examples-extra",
        ],
    };
    (dirs.iter())
        .flat_map(|d| case_files_ext(root, d, ext))
        .collect()
}

/// The surface programs of `examples/`, `playground/landing/` and `tests/examples-extra/`.
pub fn surface_example_files() -> Vec<PathBuf> {
    example_files("weir")
}

/// A `tests/corpus` case with a program (a `//~ PARSE` case has none).
pub struct CorpusProgram {
    /// `accept/<file>` or `reject/<file>`.
    pub name: String,
    pub src: String,
    /// The case is in `accept/`.
    pub accept: bool,
}

/// Every `tests/corpus` case with a program, accept cases first, each directory sorted.
pub fn programs() -> Vec<CorpusProgram> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let mut out = Vec::new();
    for (dir, accept) in [("accept", true), ("reject", false)] {
        for f in case_files(&root, dir) {
            let src = std::fs::read_to_string(&f).expect("read case");
            if !src
                .lines()
                .any(|l| annotation(l).is_some_and(|(k, _)| k == "PARSE"))
            {
                let name = format!("{dir}/{}", f.file_name().unwrap().to_string_lossy());
                out.push(CorpusProgram { name, src, accept });
            }
        }
    }
    out
}

/// Runs `f` on a thread with a `STACK` stack.
pub fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("no panic")
}

/// How many workers `par_map` runs: `WEIR_TEST_JOBS` when set, else every core affinity allows
/// (`available_parallelism`), so a driver running several suites at once can split the cores.
pub fn jobs() -> usize {
    match std::env::var("WEIR_TEST_JOBS") {
        Ok(v) => match v.parse::<usize>() {
            Ok(n) if n > 0 => n,
            _ => panic!("WEIR_TEST_JOBS={v:?}: expected a positive integer"),
        },
        Err(_) => std::thread::available_parallelism().map_or(1, |n| n.get()),
    }
}

/// The most items a `par_map` may come to run at once. `just land` hands a running suite the cpus
/// others free (scripts/land_dispatch.sh) and sets `WEIR_TEST_WIDEST`, the cpus of its own mask:
/// the suite then runs an item on each cpu it has been given so far. Else `jobs()`, for good.
static WIDEST: LazyLock<Option<usize>> =
    LazyLock::new(|| env_num("WEIR_TEST_WIDEST").map(|n| n as usize));

/// The items every `par_map` of the process runs, at most `width` at once. libtest runs a
/// binary's tests on as many threads, so pools of their own ran `jobs()` squared (64 compiles and
/// runs on a landing's 8 cpus, where a 22 s `weir test --native` passed `TOOL_LIMIT`).
struct Slots {
    held: usize,
    width: usize,
    /// When `width` was last read.
    read: Instant,
    /// The longest an item has taken, for the next landing's plan (`WEIR_TEST_LONGEST`).
    longest: Duration,
}

/// How long a width stands before it is read again.
const WIDTH_STANDS: Duration = Duration::from_millis(100);

impl Slots {
    fn width() -> usize {
        match *WIDEST {
            Some(n) => std::thread::available_parallelism().map_or(1, |now| now.get().min(n)),
            None => jobs(),
        }
    }

    fn lock() -> std::sync::MutexGuard<'static, Slots> {
        SLOTS.lock().unwrap_or_else(|p| p.into_inner())
    }
}

static SLOTS: LazyLock<Mutex<Slots>> = LazyLock::new(|| {
    Mutex::new(Slots {
        held: 0,
        width: Slots::width(),
        read: Instant::now(),
        longest: Duration::ZERO,
    })
});
/// A slot was given back, or a `par_map` has no item left.
static FREED: Condvar = Condvar::new();

/// How long an item runs that `trim` follows: one that takes gigabytes takes longer.
const TRIMMED: Duration = Duration::from_secs(1);

/// Gives the system the pages glibc keeps of what was freed: a worker's arena keeps all it ever
/// held, and the workers of `native` kept 53 GB of what lowering selfhost/ had freed.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn trim() {
    // SAFETY: glibc's `int malloc_trim(size_t pad)` moves and frees no block, and locks each
    // arena it reads.
    unsafe extern "C" {
        safe fn malloc_trim(pad: usize) -> std::ffi::c_int;
    }
    // Whether it gave any back is of no use here.
    let _ = malloc_trim(0);
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn trim() {}

/// One of `SLOTS`, held while an item runs and given back when it ends or panics.
struct Slot(Instant);

impl Slot {
    /// A slot, or `None` once `over`: no item is left to run in it.
    fn take(over: impl Fn() -> bool) -> Option<Slot> {
        let mut slots = Slots::lock();
        loop {
            if over() {
                // The slot this thread was woken for is another's.
                FREED.notify_one();
                return None;
            }
            if WIDEST.is_some() && slots.read.elapsed() >= WIDTH_STANDS {
                (slots.width, slots.read) = (Slots::width(), Instant::now());
            }
            if slots.held < slots.width {
                slots.held += 1;
                return Some(Slot(Instant::now()));
            }
            slots = FREED
                .wait_timeout(slots, WIDTH_STANDS)
                .unwrap_or_else(|p| p.into_inner())
                .0;
        }
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        let took = self.0.elapsed();
        if took >= TRIMMED {
            trim();
        }
        let mut slots = Slots::lock();
        slots.held -= 1;
        if took > slots.longest {
            slots.longest = took;
            if let Some(path) = std::env::var_os("WEIR_TEST_LONGEST") {
                // A plan without it is a slower landing, no failure.
                let _ = std::fs::write(path, format!("{:.1}\n", took.as_secs_f64()));
            }
        }
        drop(slots);
        FREED.notify_one();
    }
}

thread_local! {
    /// This thread is a `par_map` worker: a `par_map` its item calls runs under that item's
    /// slot, since taking more while every slot waits on such a call would never end.
    static WORKER: Cell<bool> = const { Cell::new(false) };
}

/// `f` over `items` on as many workers as `SLOTS` has, each on a `STACK` stack; results in
/// `items`' order.
/// A panic in `f` propagates once the workers have stopped.
pub fn par_map<I: Sync, R: Send>(items: &[I], f: impl Fn(&I) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let nested = WORKER.get();
    let most = WIDEST.filter(|_| !nested).unwrap_or_else(jobs);
    let workers = most.min(items.len().max(1));
    let mut out: Vec<Option<R>> = std::iter::repeat_with(|| None).take(items.len()).collect();
    let done: Vec<Vec<(usize, R)>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(s, || {
                        WORKER.set(true);
                        let mut mine = Vec::new();
                        let over = || next.load(Ordering::Relaxed) >= items.len();
                        loop {
                            let _slot = if nested { None } else { Slot::take(over) };
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            let Some(item) = items.get(i) else { break mine };
                            mine.push((i, f(item)));
                        }
                    })
                    .expect("spawn worker")
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
            .collect()
    });
    for (i, r) in done.into_iter().flatten() {
        out[i] = Some(r);
    }
    out.into_iter()
        .map(|r| r.expect("every item mapped"))
        .collect()
}

/// What `weir check <name>` prints for the surface program `src`, a file that loads no other
/// and is in no package.
pub fn check_printed(name: &str, src: &str) -> weir::cli::Printed {
    let cmd = weir::cli::Command::Check { explain: None };
    let an = weir::Analysis::load(name, src, &weir::surface::NoFiles, cmd.load_options(false));
    weir::cli::printed(
        &an,
        &weir::package::Packages::default(),
        &cmd,
        weir::diagnostics::Layout::Human,
    )
}

/// Limit for a built test binary or a harness run; a hang fails the test instead of stalling it.
/// As `TOOL_LIMIT`, it judges no speed.
pub const RUN_LIMIT: Duration = Duration::from_secs(600);
/// Limit for a compiler or other tool the tests invoke (`weir build`, clang, objdump). It catches
/// a hang and judges no speed: far above what a run takes on a host several times overbooked.
pub const TOOL_LIMIT: Duration = Duration::from_secs(1200);

/// `Command::output` with a deadline. Runs with captured stdout and stderr and stdin closed. If
/// the process is still running after `limit` it is killed and the error is `TimedOut`, naming
/// the program.
pub trait OutputWithin {
    fn output_within(&mut self, limit: Duration) -> io::Result<Output>;
}

impl OutputWithin for Command {
    fn output_within(&mut self, limit: Duration) -> io::Result<Output> {
        let what = format!("{:?}", self.get_program());
        let mut child = self
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let mut out_pipe = child.stdout.take().expect("piped stdout");
        let mut err_pipe = child.stderr.take().expect("piped stderr");
        // Drained concurrently so a full pipe cannot stall the child.
        let out_thread = std::thread::spawn(move || {
            let mut b = Vec::new();
            out_pipe.read_to_end(&mut b).map(|_| b)
        });
        let err_thread = std::thread::spawn(move || {
            let mut b = Vec::new();
            err_pipe.read_to_end(&mut b).map(|_| b)
        });
        let deadline = Instant::now() + limit;
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    format!("{what} still running after {limit:?}; killed"),
                ));
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let stdout = out_thread.join().expect("stdout reader")?;
        let stderr = err_thread.join().expect("stderr reader")?;
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    }
}

pub fn examples_md() -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/core-examples.md"))
        .expect("read docs/core-examples.md")
}

/// A ```` ```w ```` block (a Core W program) of docs/core-examples.md.
pub struct MdProgram {
    /// The 1-based line of the opening fence.
    pub line: usize,
    pub src: String,
    /// The index (into the document's lines) after the closing fence.
    pub end: usize,
}

/// The ```` ```w ```` blocks of docs/core-examples.md, in order.
pub fn examples_md_programs(doc: &str) -> Vec<MdProgram> {
    let lines: Vec<&str> = doc.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        match block(&lines, i, "w") {
            Some((src, end)) => {
                out.push(MdProgram {
                    line: i + 1,
                    src,
                    end,
                });
                i = end;
            }
            None => i += 1,
        }
    }
    out
}

/// The pages of the agent skill `skills/weir`: the one loaded whole, then those it names for a
/// kind of program.
pub const SKILL_PAGES: [&str; 4] = [
    "skills/weir/SKILL.md",
    "skills/weir/references/memory.md",
    "skills/weir/references/tasks-and-network.md",
    "skills/weir/references/testing.md",
];

/// The fenced block opening at `lines[i]` (```` ```<info> ````, `info` non-empty): its info
/// string, its body and the index after its closing fence.
pub fn fence<'a>(lines: &[&'a str], i: usize) -> Option<(&'a str, String, usize)> {
    let info = lines.get(i)?.trim_end().strip_prefix("```")?;
    if info.is_empty() {
        return None;
    }
    let end = (i + 1..lines.len()).find(|&j| lines[j].trim_end() == "```")?;
    Some((info, lines[i + 1..end].join("\n"), end + 1))
}

/// The fenced block of kind `lang` opening at `lines[i]`: its body and the index after its close.
pub fn block(lines: &[&str], i: usize, lang: &str) -> Option<(String, usize)> {
    fence(lines, i)
        .filter(|(info, ..)| *info == lang)
        .map(|(_, body, end)| (body, end))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ErrorAnn {
    pub rule: String,
    pub line: u32,
}

/// What an accepted case's runs must show.
#[derive(Clone, Default, Debug)]
pub struct Run {
    /// `//~ OUTCOME`: the default path's outcome.
    pub outcome: Option<Outcome>,
    /// `//~ EVERY`: the outcome of every path.
    pub every: Option<Outcome>,
    /// `//~ TRACE`: the default path's trace.
    pub trace: Option<Vec<String>>,
    /// `//~ OUTCOMES o1 | o2 …`: the exact set of distinct outcomes over every explored path.
    pub outcomes: Option<Vec<Outcome>>,
    /// `//~ IO-FAULTS n`: the `Rare::IoFaults` budget for the case's explores and runs.
    pub io_faults: Option<u32>,
    /// `//~ WEAK n`: the `Rare::Weak` budget for an accept case's explores and runs (core.md §4
    /// *Weak memory*).
    pub weak: Option<u32>,
}

impl Run {
    /// Each expectation of `self`, else `base`'s.
    pub fn or(self, base: Run) -> Run {
        Run {
            outcome: self.outcome.or(base.outcome),
            every: self.every.or(base.every),
            trace: self.trace.or(base.trace),
            outcomes: self.outcomes.or(base.outcomes),
            io_faults: self.io_faults.or(base.io_faults),
            weak: self.weak.or(base.weak),
        }
    }
}

/// A case's annotations, by the directory that gives its verdict.
#[derive(Debug)]
pub enum Expect {
    /// `//~ PARSE @<line>`: the user-file line of the expected parse error.
    Parse(u32),
    Reject {
        errors: Vec<ErrorAnn>,
        /// `//~ UNCHECKED <category>`: what the run without the checker ends in.
        unchecked: Option<Category>,
        io_faults: Option<u32>,
    },
    Accept(Run),
}

/// The category of a run's result (core.md §4), with its monitor or limit: what `//~ UNCHECKED`
/// names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    Outcome,
    Violation(Monitor),
    Inconclusive(Limit),
    IllFormed,
}

impl Category {
    pub fn of(r: &RunResult) -> Category {
        match r {
            RunResult::Outcome { .. } => Category::Outcome,
            RunResult::Violation(v) => Category::Violation(v.monitor),
            RunResult::Inconclusive { limit, .. } => Category::Inconclusive(*limit),
            RunResult::IllFormed(_) => Category::IllFormed,
        }
    }

    pub fn of_stop(r: &StopReason) -> Category {
        match r {
            StopReason::Violation(v) => Category::Violation(v.monitor),
            StopReason::IllFormed(_) => Category::IllFormed,
        }
    }
}

impl std::fmt::Display for Category {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Category::Outcome => f.write_str("outcome"),
            Category::Violation(m) => write!(f, "violation {m}"),
            Category::Inconclusive(l) => write!(f, "inconclusive {l}"),
            Category::IllFormed => f.write_str("ill-formed"),
        }
    }
}

impl std::str::FromStr for Category {
    type Err = String;

    fn from_str(s: &str) -> Result<Category, String> {
        const LIMITS: [Limit; 4] = [Limit::Fuel, Limit::Depth, Limit::Deadlock, Limit::Memory];
        fn named<T: Copy + std::fmt::Display>(all: &[T], name: &str) -> Option<T> {
            all.iter().copied().find(|x| x.to_string() == name)
        }
        let found = match s.split_once(' ') {
            None if s == "outcome" => Some(Category::Outcome),
            None if s == "ill-formed" => Some(Category::IllFormed),
            Some(("violation", m)) => named(Monitor::ALL, m).map(Category::Violation),
            Some(("inconclusive", l)) => named(&LIMITS, l).map(Category::Inconclusive),
            _ => None,
        };
        found.ok_or_else(|| format!("bad `//~ UNCHECKED {s}`"))
    }
}

fn unquote(s: &str) -> String {
    s.trim().trim_matches('"').to_string()
}

/// The annotation key and value of a `//~` line, if it is one.
fn annotation(line: &str) -> Option<(&str, &str)> {
    let rest = line.trim().strip_prefix("//~")?.trim();
    let (key, val) = rest.split_once(' ').unwrap_or((rest, ""));
    Some((key, val.trim()))
}

/// The `//~ ERROR` annotations of `src` that parse, for tools that read a file before it is
/// validated (blessing, explain's line sample).
pub fn error_anns(src: &str) -> impl Iterator<Item = ErrorAnn> + '_ {
    (src.lines().filter_map(annotation))
        .filter(|(k, _)| *k == "ERROR")
        .filter_map(|(_, v)| parse_error_ann(v).ok())
}

fn parse_error_ann(val: &str) -> Result<ErrorAnn, String> {
    parse_rule_ann("ERROR", val)
}

/// A `//~ <key> <rule> @<line>` annotation's value `val`.
fn parse_rule_ann(key: &str, val: &str) -> Result<ErrorAnn, String> {
    let mut words = val.split_whitespace();
    let rule = words
        .next()
        .ok_or_else(|| format!("`//~ {key}` without a rule"))?
        .to_string();
    let line = words
        .next()
        .ok_or_else(|| format!("`//~ {key} {val}` has no `@<line>`"))?;
    let line = line
        .strip_prefix('@')
        .and_then(|n| n.parse().ok())
        .ok_or_else(|| format!("bad location `{line}` in `//~ {key} {val}`"))?;
    if words.next().is_some() {
        return Err(format!("trailing text in `//~ {key} {val}`"));
    }
    Ok(ErrorAnn { rule, line })
}

/// The annotations of a surface case (`annotations`), with its `//~ WARNING <rule> @<line>`s:
/// the warnings it reports, exactly, as a set (design decision 91). A case in either directory
/// may carry them; a Core W case carries none (`annotations` refuses the key).
pub fn surface_annotations(src: &str, accept: bool) -> Result<(Expect, Vec<ErrorAnn>), String> {
    fn warning(l: &str) -> Option<(&str, &str)> {
        annotation(l).filter(|(k, _)| *k == "WARNING")
    }
    let warnings = (src.lines().filter_map(warning))
        .map(|(_, v)| parse_rule_ann("WARNING", v))
        .collect::<Result<Vec<_>, _>>()?;
    let rest: String = (src.lines().filter(|l| warning(l).is_none()))
        .flat_map(|l| [l, "\n"])
        .collect();
    Ok((annotations(&rest, accept)?, warnings))
}

fn outcome_ann(key: &str, val: &str) -> Result<Outcome, String> {
    let (k, v) = val.split_once(' ').unwrap_or((val, ""));
    Ok(match k {
        "value" => Outcome::Value(v.trim().to_string()),
        "unwind" => Outcome::Unwind(unquote(v)),
        "halt" => Outcome::Halt(unquote(v)),
        "exit" => Outcome::Exit(v.trim().parse().map_err(|_| format!("bad {key} `{val}`"))?),
        _ => return Err(format!("bad {key} `{val}`")),
    })
}

/// The annotations of a case in `accept/` (`accept`) or `reject/`; an annotation its directory
/// does not take is an error.
pub fn annotations(src: &str, accept: bool) -> Result<Expect, String> {
    let mut run = Run::default();
    let (mut errors, mut unchecked, mut parse) = (Vec::new(), None, None);
    let mut keys: Vec<&str> = Vec::new();
    for line in src.lines() {
        let Some((key, val)) = annotation(line) else {
            continue;
        };
        match key {
            "ERROR" => errors.push(parse_error_ann(val)?),
            "OUTCOME" => run.outcome = Some(outcome_ann(key, val)?),
            "EVERY" => run.every = Some(outcome_ann(key, val)?),
            "OUTCOMES" => {
                let mut want: Vec<Outcome> = Vec::new();
                for o in val.split('|').map(str::trim) {
                    let o = outcome_ann("OUTCOMES", o)?;
                    if want.contains(&o) {
                        return Err(format!("duplicate outcome in `//~ OUTCOMES {val}`"));
                    }
                    want.push(o);
                }
                run.outcomes = Some(want);
            }
            "IO-FAULTS" => {
                run.io_faults = Some(
                    val.parse()
                        .map_err(|_| format!("bad `//~ IO-FAULTS {val}`"))?,
                );
            }
            "WEAK" => {
                run.weak = Some(val.parse().map_err(|_| format!("bad `//~ WEAK {val}`"))?);
            }
            "TRACE" => run.trace = Some(trace_events(val)?),
            "UNCHECKED" => unchecked = Some(val.parse()?),
            "PARSE" => {
                let line = val
                    .strip_prefix('@')
                    .and_then(|n| n.parse().ok())
                    .ok_or_else(|| format!("bad location in `//~ PARSE {val}`"))?;
                if parse.replace(line).is_some() {
                    return Err("more than one `//~ PARSE`".into());
                }
            }
            _ => return Err(format!("unknown annotation `{}`", line.trim())),
        }
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    let carried = |which: &str, of: &[&str]| {
        (keys.iter().find(|k| of.contains(k))).map(|k| format!("{which} case carries `//~ {k}`"))
    };
    if let Some(line) = parse {
        if accept {
            return Err("accept case carries `//~ PARSE`".into());
        }
        if keys.len() > 1 {
            return Err("a `//~ PARSE` case carries no other annotation".into());
        }
        return Ok(Expect::Parse(line));
    }
    if accept {
        return match carried("accept", &["ERROR", "UNCHECKED"]) {
            Some(e) => Err(e),
            None => Ok(Expect::Accept(run)),
        };
    }
    if let Some(e) = carried("reject", &["OUTCOME", "EVERY", "TRACE", "OUTCOMES", "WEAK"]) {
        return Err(e);
    }
    if errors.is_empty() {
        return Err("reject case has no `//~ ERROR`".into());
    }
    Ok(Expect::Reject {
        errors,
        unchecked,
        io_faults: run.io_faults,
    })
}

/// A `//~ TRACE` line's events, comma-separated; an event holding a comma is a quoted string
/// (`"fatal:m: a, b"`, with `\"` and `\\` escapes).
fn trace_events(val: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut rest = val.trim_start();
    while !rest.is_empty() {
        if let Some(q) = rest.strip_prefix('"') {
            let mut ev = String::new();
            let mut chars = q.char_indices();
            let end = loop {
                match chars.next() {
                    Some((i, '"')) => break i + 1,
                    Some((_, '\\')) => match chars.next() {
                        Some((_, c)) => ev.push(c),
                        None => return Err(format!("bad escape in `//~ TRACE {val}`")),
                    },
                    Some((_, c)) => ev.push(c),
                    None => return Err(format!("unterminated event in `//~ TRACE {val}`")),
                }
            };
            out.push(ev);
            rest = q[end..].trim_start();
            rest = match rest.strip_prefix(',') {
                Some(r) => r.trim_start(),
                None if rest.is_empty() => rest,
                None => return Err(format!("expected `,` after an event in `//~ TRACE {val}`")),
            };
        } else {
            let (ev, r) = rest.split_once(',').unwrap_or((rest, ""));
            if !ev.trim().is_empty() {
                out.push(ev.trim().to_string());
            }
            rest = r.trim_start();
        }
    }
    Ok(out)
}

/// A reported diagnostic: what it reports, its primary span and its rendering.
pub struct Reported {
    pub code: Code,
    pub span: Span,
    pub shown: String,
}

/// `diags` as `Reported`s.
pub fn reported(sm: &SourceMap, diags: &[weir::check::Diag]) -> Vec<Reported> {
    (diags.iter())
        .map(|d| Reported {
            code: Code::Check(d.rule),
            span: d.span,
            shown: sm.show(d).to_string(),
        })
        .collect()
}

/// The renderings of `got`, one per line.
pub fn shown(got: &[Reported]) -> String {
    got.iter()
        .map(|r| r.shown.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

/// The (rule, line) set of `got` equals the annotated one; `outside(span)` marks a diagnostic
/// an `@<line>` cannot name (a prelude line number would match by accident).
pub fn match_errors(
    sm: &SourceMap,
    exp: &[ErrorAnn],
    got: &[Reported],
    outside: impl Fn(Span) -> bool,
) -> Result<(), String> {
    if let Some(r) = got.iter().find(|r| outside(r.span)) {
        return Err(format!(
            "diagnostic outside the case file (`@<line>` cannot name it): {}",
            r.shown
        ));
    }
    let lines: BTreeSet<(&str, u32)> = (got.iter())
        .map(|r| (r.code.name(), sm.loc(r.span).line))
        .collect();
    let mut want = BTreeSet::new();
    for a in exp {
        if !want.insert((a.rule.as_str(), a.line)) {
            return Err(format!("duplicate `//~ ERROR {} @{}`", a.rule, a.line));
        }
    }
    if lines != want {
        return Err(format!(
            "missing: [{}], unexpected: [{}]; got:\n{}",
            pairs(want.difference(&lines)),
            pairs(lines.difference(&want)),
            shown(got)
        ));
    }
    Ok(())
}

fn pairs<'a>(it: impl Iterator<Item = &'a (&'a str, u32)>) -> String {
    it.map(|(r, l)| format!("{r} @{l}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Judges a checked case against `exp` (not `Parse`), given its reported `diags` (`outside` as
/// in `match_errors`). An accept case must report nothing and pass `check_accept_run`. A reject
/// case must match its `//~ ERROR`s; then, if it elaborated, its unchecked program explores
/// every `coin()` path without panicking, sleep sets agree, and the run ends in the
/// `//~ UNCHECKED` category when one is given.
pub fn judge(
    an: &weir::Analysis,
    exp: Expect,
    diags: &[Reported],
    outside: impl Fn(Span) -> bool,
) -> Result<(), String> {
    let sm = an.sources();
    let (errors, unchecked, io_faults) = match exp {
        Expect::Accept(_) if !diags.is_empty() => return Err(shown(diags)),
        Expect::Accept(run) => {
            return check_accept_run(an, &run).map(|_| ());
        }
        Expect::Reject { errors, .. } if diags.is_empty() => {
            let rules: Vec<_> = errors.iter().map(|a| &a.rule).collect();
            return Err(format!("accepted; expected {rules:?}"));
        }
        Expect::Reject {
            errors,
            unchecked,
            io_faults,
        } => (errors, unchecked, io_faults),
        Expect::Parse(_) => unreachable!("a parse case is judged by its parse"),
    };
    match_errors(sm, &errors, diags, outside)?;
    // A surface case rejected before elaboration has no program to run.
    let Ok(idx) = an.unchecked_index() else {
        return Ok(());
    };
    let limits = Limits {
        fuel: 10_000,
        depth: 500,
        ..Limits::DEFAULT
    }
    .with(Rare::IoFaults, io_faults.unwrap_or(0));
    let none = interp::explore(&idx, "main", limits, budget(), Reduction::None, None);
    reduction_agrees(&idx, limits, budget(), &none)?;
    let Some(want) = unchecked else {
        return Ok(());
    };
    let r = match none.stopped {
        Some(s) => s.reason.into(),
        None => interp::run(&idx, limits),
    };
    if Category::of(&r) != want {
        return Err(format!(
            "unchecked run: expected {want}, got {}",
            sm.show(&r)
        ));
    }
    Ok(())
}

/// Rewrites `src`'s ERROR lines to `got` (`(line, rule)` pairs); `None` when nothing changes.
fn blessed_lines(src: &str, got: &BTreeSet<(u32, &str)>) -> Option<String> {
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let is_error = |l: &str| annotation(l).is_some_and(|(k, _)| k == "ERROR");
    let old: Vec<usize> = (0..lines.len()).filter(|&i| is_error(lines[i])).collect();
    // Without old ERROR lines the block goes under the header line.
    let at = old.first().copied().unwrap_or(1.min(lines.len()));
    // Lines past the block shift by the change in ERROR line count.
    let shift = |l: u32| -> u32 {
        let i = l as usize;
        if i == 0 || i - 1 < at {
            return l;
        }
        let removed = old.iter().filter(|&&o| o < i - 1).count();
        (i - removed + got.len()) as u32
    };
    let eol = if src.contains("\r\n") { "\r\n" } else { "\n" };
    let block: String = got
        .iter()
        .map(|(l, r)| format!("//~ ERROR {r} @{}{eol}", shift(*l)))
        .collect();
    let mut out = String::with_capacity(src.len() + block.len());
    for (i, l) in lines.iter().enumerate() {
        if i == at {
            out.push_str(&block);
        }
        if !is_error(l) {
            out.push_str(l);
        }
    }
    if at == lines.len() {
        out.push_str(&block);
    }
    (out != src).then_some(out)
}

/// How a blessed file's ERROR rules changed: rules no longer reported, rules newly reported.
/// Equal rule sets mean only lines moved.
pub type Move = (BTreeSet<String>, BTreeSet<String>);

/// Rewrites the reject file `path` (source `src`)'s ERROR lines to `got`'s (rule, line) set;
/// the rule move if the file changed.
pub fn bless_file(
    path: &Path,
    src: &str,
    sm: &SourceMap,
    got: &[Reported],
) -> Result<Option<Move>, String> {
    let lines: BTreeSet<(u32, &str)> = (got.iter())
        .map(|r| (sm.loc(r.span).line, r.code.name()))
        .collect();
    let Some(new) = blessed_lines(src, &lines) else {
        return Ok(None);
    };
    std::fs::write(path, new).map_err(|e| e.to_string())?;
    let old: BTreeSet<String> = error_anns(src).map(|a| a.rule).collect();
    let now: BTreeSet<String> = got.iter().map(|r| r.code.name().to_string()).collect();
    let gone = old.difference(&now).cloned().collect();
    let came = now.difference(&old).cloned().collect();
    Ok(Some((gone, came)))
}

fn print_bless_moves(moves: &BTreeMap<Move, Vec<String>>) {
    let n: usize = moves.values().map(Vec::len).sum();
    println!("\nbless: {n} files changed");
    let set = |s: &BTreeSet<String>| s.iter().cloned().collect::<Vec<_>>().join(", ");
    for ((gone, came), files) in moves {
        if gone.is_empty() && came.is_empty() {
            println!("  lines moved, same rules ({}):", files.len());
        } else {
            println!(
                "  {{{}}} -> {{{}}} ({}):",
                set(gone),
                set(came),
                files.len()
            );
        }
        for f in files {
            println!("    {f}");
        }
    }
}

/// What a custom harness was asked, in libtest's protocol, which `cargo test`, cargo-nextest and
/// cargo-gamma all speak: `--list` lists every selected case as `<name>: test` (none with
/// `--ignored`: no case is ignored); otherwise the cases it runs. A case is selected when a pattern
/// is part of its name (all of it with `--exact`; every case without patterns) and no `--skip`
/// pattern is.
pub struct Selection {
    pats: Vec<String>,
    skips: Vec<String>,
    exact: bool,
    ignored: bool,
    list: bool,
}

impl Selection {
    pub fn from_args() -> Selection {
        let mut s = Selection {
            pats: Vec::new(),
            skips: Vec::new(),
            exact: false,
            ignored: false,
            list: false,
        };
        let mut args = std::env::args().skip(1);
        while let Some(a) = args.next() {
            match a.as_str() {
                "--list" => s.list = true,
                "--exact" => s.exact = true,
                "--ignored" => s.ignored = true,
                "--skip" => s.skips.extend(args.next()),
                // libtest's options that take their value as the next argument.
                "--format" | "--test-threads" | "--logfile" | "--color" | "--shuffle-seed"
                | "-Z" => {
                    args.next();
                }
                _ => match a.strip_prefix("--skip=") {
                    Some(p) => s.skips.push(p.to_string()),
                    None if a.starts_with('-') => {}
                    None => s.pats.push(a),
                },
            }
        }
        s
    }

    /// Whether patterns narrowed the run (finding no case is then not a failure).
    pub fn narrowed(&self) -> bool {
        !self.pats.is_empty()
    }

    pub fn selects(&self, name: &str) -> bool {
        let hit = |p: &String| {
            if self.exact {
                name == p
            } else {
                name.contains(p.as_str())
            }
        };
        !self.ignored
            && (self.pats.is_empty() || self.pats.iter().any(hit))
            && !self.skips.iter().any(|p| name.contains(p.as_str()))
    }

    /// The case names asked for exactly (`--exact <name>…`, not listing), each still to pass
    /// `selects`, so a harness can read those cases alone instead of walking its directories;
    /// `None` otherwise.
    pub fn exactly(&self) -> Option<&[String]> {
        (self.exact && !self.list && !self.ignored && !self.pats.is_empty()).then_some(&self.pats)
    }

    /// With `--list`, prints `names` as libtest's terse listing does and returns `true`: the
    /// harness runs nothing.
    pub fn listed<'n>(&self, names: impl IntoIterator<Item = &'n str>) -> bool {
        if self.list {
            for n in names.into_iter().filter(|n| self.selects(n)) {
                println!("{n}: test");
            }
        }
        self.list
    }
}

/// `WEIR_BLESS=1`: rewrite what the case files expect to what the tool reports.
pub fn blessing() -> bool {
    std::env::var("WEIR_BLESS").is_ok_and(|v| v == "1")
}

/// A custom harness's cases on every core: `bless` (when blessing) rewrites a case file first,
/// then `run` checks it; a panic fails only its case. Prints each case's `ok`/`FAIL` line in
/// order and, when blessing, the files changed grouped by rule move (the list a decisions.md
/// entry gives per cause); returns (passed, failed). With `--fail-fast` (libtest's flag, so one
/// `cargo test -- -Zunstable-options --fail-fast` reaches both kinds of harness) the first
/// failure is printed at once and ends the process, as libtest's does, without waiting for the
/// cases in flight: `weir-mutants` needs one failure, and a case its mutant makes diverge would
/// otherwise hold back every line until the timeout killed the process unprinted.
pub fn run_cases<C: Sync>(
    cases: &[C],
    name: impl Fn(&C) -> &str + Sync,
    bless: Option<impl Fn(&C) -> Result<Option<Move>, String> + Sync>,
    run: impl Fn(&C) -> Result<(), String> + Sync,
) -> (usize, usize) {
    let fail_fast = std::env::args().any(|a| a == "--fail-fast");
    let fail_line =
        |name: &str, e: &str| format!("FAIL {name}\n     {}", e.replace('\n', "\n     "));
    let results = par_map(cases, |c| {
        let moved = match &bless {
            Some(b) => guarded(|| b(c)),
            None => Ok(None),
        };
        let r = moved.and_then(|moved| guarded(|| run(c)).map(|()| moved));
        if fail_fast && let Err(e) = &r {
            let mut out = io::stdout().lock();
            let _ = writeln!(out, "{}", fail_line(name(c), e));
            let _ = out.flush();
            std::process::exit(1);
        }
        r
    });
    let (mut pass, mut fail) = (0, 0);
    let mut moves: BTreeMap<Move, Vec<String>> = BTreeMap::new();
    for (c, r) in cases.iter().zip(results) {
        let name = name(c);
        match r {
            Ok(moved) => {
                if let Some(m) = moved {
                    moves.entry(m).or_default().push(name.to_string());
                }
                pass += 1;
                println!("ok   {name}");
            }
            Err(e) => {
                fail += 1;
                println!("{}", fail_line(name, &e));
            }
        }
    }
    if bless.is_some() {
        print_bless_moves(&moves);
    }
    (pass, fail)
}

thread_local! {
    /// Inside `caught`: the panic hook records instead of printing.
    static QUIET: Cell<bool> = const { Cell::new(false) };
    /// The last panic `caught` saw on this thread.
    static PANIC: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Runs `f` under `catch_unwind`; a panic becomes an `Err` carrying its message and location,
/// and is not printed. The hook is installed once and stays silent only on threads inside
/// `caught`, so parallel callers cannot restore each other's hooks.
pub fn caught<R>(f: impl FnOnce() -> R) -> Result<R, String> {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let prev = panic::take_hook();
        panic::set_hook(Box::new(move |info| match QUIET.get() {
            true => PANIC.with(|p| *p.borrow_mut() = Some(info.to_string())),
            false => prev(info),
        }));
    });
    let was = QUIET.replace(true);
    let r = panic::catch_unwind(AssertUnwindSafe(f));
    QUIET.set(was);
    r.map_err(|_| {
        PANIC
            .with(|p| p.borrow_mut().take())
            .unwrap_or_else(|| "panicked".into())
    })
}

/// `caught` for a fallible `f`.
pub fn guarded<T>(f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    caught(f).and_then(|r| r)
}

/// Checks that an accepted program explores every path (`MAX_PATHS` at most) without violations
/// or inconclusives, that every path is a walk of its check's run-order graph (`conforms`), that
/// it matches `exp`, and that sleep sets agree (`reduction_agrees`); returns the exploration.
pub fn check_accept_run(an: &weir::Analysis, exp: &Run) -> Result<Exploration, String> {
    let (idx, sm) = (&an.accepted().expect("checked"), an.sources());
    let limits = (Limits::DEFAULT.with(Rare::IoFaults, exp.io_faults.unwrap_or(0)))
        .with(Rare::Weak, exp.weak.unwrap_or(0));
    let mut walk = Walk::default();
    let ex = interp::explore(
        idx,
        "main",
        limits,
        budget(),
        Reduction::None,
        Some(&mut walk),
    );
    conforms(an, &walk)?;
    if let Some(s) = &ex.stopped {
        return Err(format!(
            "{} on coin path {}: {}",
            Category::of_stop(&s.reason),
            s.coins,
            sm.show(&s.reason)
        ));
    }
    if !ex.exhaustive() || ex.inconclusive > 0 {
        return Err(format!(
            "{} paths run, exhaustive: {}, inconclusive: {}",
            ex.paths,
            ex.exhaustive(),
            ex.inconclusive
        ));
    }
    if let Some(o) = &exp.every
        && ex.outcomes.iter().any(|(got, ..)| got != o)
    {
        let got: Vec<String> = (ex.outcomes.iter())
            .map(|(o, n, _)| format!("{o} ({n})"))
            .collect();
        return Err(format!(
            "expected {o} on every path, got {}",
            got.join(", ")
        ));
    }
    if let Some(want) = &exp.outcomes {
        let got: Vec<Outcome> = ex.outcomes.iter().map(|(o, ..)| o.clone()).collect();
        let missing: Vec<String> = want
            .iter()
            .filter(|w| !got.contains(*w))
            .map(ToString::to_string)
            .collect();
        let extra: Vec<String> = got
            .iter()
            .filter(|g| !want.contains(*g))
            .map(ToString::to_string)
            .collect();
        if !missing.is_empty() || !extra.is_empty() {
            return Err(format!(
                "outcomes: missing [{}], unexpected [{}]",
                missing.join(", "),
                extra.join(", ")
            ));
        }
    }
    // The default path runs first, so it reached the first outcome.
    let (default, ..) = &ex.outcomes[0];
    if let Some(o) = &exp.outcome
        && o != default
    {
        return Err(format!("expected outcome {o}, got {default}"));
    }
    if let Some(t) = &exp.trace {
        let r = interp::run(idx, limits);
        if !matches!(&r, RunResult::Outcome { trace, .. } if trace == t) {
            return Err(format!(
                "expected trace {}, got {}",
                t.join(", "),
                sm.show(&r)
            ));
        }
    }
    reduction_agrees(idx, limits, budget(), &ex)?;
    Ok(ex)
}

/// Sleep sets must reach what the unreduced exploration `none` (under `limits` and `budget`)
/// reached and never more paths (decisions 403, 890): the same violation class, or the same
/// outcomes and inconclusive presence when the unreduced exploration finished. Returns the
/// reduced exploration.
pub fn reduction_agrees(
    idx: &weir::check::Index<'_>,
    limits: Limits,
    budget: ExploreBudget,
    none: &Exploration,
) -> Result<Exploration, String> {
    let sleep = interp::explore(idx, "main", limits, budget, Reduction::SleepSets, None);
    let category = |s: &interp::Stopped| Category::of_stop(&s.reason);
    match (&none.stopped, &sleep.stopped) {
        (Some(a), Some(b)) if category(a) != category(b) => Err(format!(
            "sleep sets find {}, unreduced finds {}",
            category(b),
            category(a)
        )),
        (Some(a), None) => Err(format!("sleep sets miss {}", category(a))),
        (None, Some(b)) if none.exhaustive() => Err(format!(
            "sleep sets find {}, unreduced exhausts without it",
            category(b)
        )),
        (None, None) if none.exhaustive() => {
            let same_outcomes = none
                .outcomes
                .iter()
                .all(|(o, ..)| sleep.outcomes.iter().any(|(p, ..)| p == o))
                && sleep
                    .outcomes
                    .iter()
                    .all(|(p, ..)| none.outcomes.iter().any(|(o, ..)| o == p));
            if !same_outcomes {
                return Err("sleep sets reach different outcomes than unreduced".into());
            }
            if !sleep.exhaustive() {
                return Err("sleep sets do not finish where unreduced does".into());
            }
            if sleep.paths > none.paths {
                return Err(format!(
                    "sleep sets run {} paths, unreduced {}",
                    sleep.paths, none.paths
                ));
            }
            if (none.inconclusive > 0) != (sleep.inconclusive > 0) {
                return Err("sleep sets disagree on inconclusive runs".into());
            }
            Ok(sleep)
        }
        _ => Ok(sleep),
    }
}

/// The control-conformance oracle (`weir::conform`): every step `walk` took is an edge of the
/// run-order graph `an`'s check visits (`Analysis::run_graph`).
pub fn conforms(an: &weir::Analysis, walk: &Walk) -> Result<(), String> {
    let misses = walk.misses(an.run_graph().expect("parsed"));
    if misses.is_empty() {
        return Ok(());
    }
    let shown: Vec<String> = misses
        .iter()
        .map(|m| an.sources().show(m).to_string())
        .collect();
    Err(format!(
        "control conformance: {} run steps outside the checked graph:\n{}",
        misses.len(),
        shown.join("\n")
    ))
}
