//! The commands `weir` runs (docs/commands.md), written once for every front end: `main.rs`
//! parses its arguments into a [`Command`] and prints to stdout and stderr, the playground
//! answers each request with what the command prints, and tests/examples.rs renders the docs'
//! outputs with it.

use std::io::Write;
use std::process::Output;

use crate::Analysis;
use crate::cache::{checks, test_runs};
use crate::check::Index;
use crate::coins::CoinPath;
use crate::diagnostics::{self, Code, Diagnostic, Layout, PackageRule, Scope};
use crate::exit::Exit;
use crate::interp::{self, Exploration, ExploreBudget, Forced, Limits, Step, StopOn};
use crate::native::manifest::{About, Origin};
use crate::native::mir::InstanceCount;
use crate::native::{BuildError, BuildOpts, DebugInfo, EmitOpts, Feature, OptLevel, Remarks};
use crate::native::{ClaimMode, Sanitizer, Target};
use crate::package::Packages;
use crate::por::Reduction;
use crate::query::{self, Query, Refusal};
use crate::runnable::{self, Around, Blocked, Cause, Through, Verdict};
use crate::surface::{LoadOptions, MANIFEST, StdLoad};
use crate::syntax::{FileId, ItemId, SourceMap, Span};

/// The version `weir --version` prints, with the commit of a build that names one in
/// `WEIR_COMMIT`.
pub fn version() -> String {
    let version = env!("CARGO_PKG_VERSION");
    match option_env!("WEIR_COMMIT") {
        Some(c) if !c.is_empty() => format!("weir {version} ({})", c.get(..12).unwrap_or(c)),
        _ => format!("weir {version}"),
    }
}

/// Whether `run` and `explore` check the program before running it.
#[derive(Clone, Copy, PartialEq)]
pub enum Gate {
    Checked,
    /// Runs a program the checker may reject, to see which monitor its rejection protects. A
    /// structurally ill-formed program ends `ill-formed` when the run reaches the construct.
    Unchecked,
}

/// A command over a program.
pub enum Command {
    /// The check's diagnostics, or `ok`; with `explain`, what the check believed at that line.
    Check {
        explain: Option<u32>,
    },
    /// Prints the Core W a `.weir` program elaborates to (or prints a `.w` program).
    Elaborate,
    Run {
        gate: Gate,
        /// The first choices, as `weir explore` prints a path (`coins::CoinPath`).
        coins: CoinPath,
        /// `--explain-path`: also prints what each rare answer of the path did (decision 4311).
        explain: bool,
        /// Prints at most this many of the run's steps to stderr before its result.
        trace: Option<u64>,
        limits: Limits,
    },
    Explore {
        gate: Gate,
        budget: ExploreBudget,
        limits: Limits,
        reduction: Reduction,
        /// Checks every path against the check's run-order graph (`crate::conform`).
        conform: bool,
        /// Which paths end the exploration early (`--stop-on-failure`).
        stop_on: StopOn,
    },
    /// Runs each `#[test]` as the entry of its own run (systems.md §13.1), explores it, or builds
    /// it as a native binary's entry and runs that.
    Test {
        runner: TestRunner,
        budget: ExploreBudget,
        limits: Limits,
        /// `--coins <test>=<path>`: the first choices of the named tests' runs, as `weir run
        /// --coins` takes them for `main`; every other test runs its default.
        coins: Vec<(String, CoinPath)>,
        /// `--filter <text>`: only the tests whose printed name contains one of these run;
        /// empty runs every test.
        filter: Vec<String>,
    },
    /// Prints the program as `KW.Program` JSON for the Lean kernel model (`model/`); with
    /// `coverage` (`--coverage`), per function whether it is inside that fragment or what keeps
    /// it out.
    Kernel {
        coverage: bool,
    },
    Interface(IfaceMode),
    /// Checks and compiles the program to a native binary (or LLVM IR text).
    Build {
        args: BuildArgs,
        emit_llvm: bool,
        /// Report every item's native instance count, not only those past `INSTANCE_NOTE`.
        instances: bool,
        /// `--cost-report[=json]`: what each function instance costs, on stdout.
        cost: Option<CostFormat>,
        out: Option<String>,
        /// `--manifest <path>`: the build's assumption ledger (systems.md §26.7).
        manifest: Option<String>,
    },
    /// Prints one fact of the check about an item or a position.
    Query(Query),
    /// Prints the diagnostics of `weir check` or `weir elaborate` as one JSON document.
    Diagnostics(Scope),
}

/// What `weir interface` does with the program's interfaces.
pub enum IfaceMode {
    /// Prints every item's.
    Print,
    /// Compares the `pub` items' with that file's.
    Check(String),
    /// Classes every item against the program at that path: the file as a base tree has it.
    Diff(String),
    /// `Diff` against the file as that revision of its git repository has it.
    Since(String),
    /// Finds the commit that last moved the interface of the item at that path.
    Blame(String),
    /// Rewrites the package's `.iface` files from the program.
    Bless,
}

/// `weir build`'s compiler options, owning what `BuildOpts` borrows.
pub struct BuildArgs {
    pub opt: OptLevel,
    pub sanitizer: Option<Sanitizer>,
    pub cpu: Option<String>,
    pub features: Vec<Feature>,
    pub debug: DebugInfo,
    pub remarks: Remarks,
    /// `--link-lib`: the libraries linked extern symbols come from, beside libc and libm.
    pub libs: Vec<String>,
    /// `--confine`: the kernel enforces the root authority (systems.md §26).
    pub confine: bool,
    /// `--assume-claims`, `--check-claims`: what the binary does with each claim
    /// (`native::ClaimMode`).
    pub claims: ClaimMode,
}

impl BuildArgs {
    /// No option: `-O0` for the host, what `weir build` compiles with by default.
    pub const O0: BuildArgs = BuildArgs {
        opt: OptLevel::O0,
        sanitizer: None,
        cpu: None,
        features: Vec::new(),
        debug: DebugInfo::None,
        remarks: Remarks::Off,
        libs: Vec::new(),
        confine: false,
        claims: ClaimMode::Stated,
    };

    fn opts(&self) -> BuildOpts<'_> {
        BuildOpts {
            opt: self.opt,
            sanitizer: self.sanitizer,
            target: Target {
                cpu: self.cpu.as_deref(),
                features: &self.features,
            },
            debug: self.debug,
            remarks: self.remarks,
            libs: &self.libs,
            confine: self.confine,
            claims: self.claims,
            cost: false,
        }
    }
}

/// The form of `weir build --cost-report`'s report (`native::cost::Report`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostFormat {
    Text,
    Json,
}

/// How `weir test` runs each test.
#[derive(Clone, Copy, PartialEq)]
pub enum TestRunner {
    /// One interpreter run.
    Run,
    /// Every path, within the budget (`--explore`).
    Explore,
    /// A native binary built from the test, run once (`--native`).
    Native,
}

impl Command {
    /// How the program is loaded for this command, as a library when `library`. A check, an
    /// interface listing and a query read a std module as a header, its committed `.iface`, in
    /// a program of another package (surface.md §11); every other module, a dependency's too,
    /// is loaded whole by every command. A run, an exploration, a build and the Core W a
    /// program elaborates to need std's bodies too, and `--bless` writes every loaded package
    /// file's interface, so it reads every body. A query and `--blame` load the whole of std
    /// (`StdLoad::Whole`): their answer about a std item, a caller in std included, is
    /// the one std's every item gives; every other command loads of std what the program names
    /// (decision 8700) and elaborates what it reaches.
    pub fn load_options(&self, library: bool) -> LoadOptions {
        let headers = matches!(
            self,
            Command::Check { .. }
                | Command::Diagnostics(Scope::Check)
                | Command::Interface(
                    IfaceMode::Print
                        | IfaceMode::Check(_)
                        | IfaceMode::Diff(_)
                        | IfaceMode::Since(_)
                        | IfaceMode::Blame(_)
                )
                | Command::Query(_)
        );
        let std = match self {
            Command::Query(_) | Command::Interface(IfaceMode::Blame(_)) => StdLoad::Whole,
            _ => StdLoad::Reached,
        };
        LoadOptions {
            headers,
            library,
            std,
            partial: crate::surface::Partial::Dropped,
        }
    }

    /// Whether the command needs only a clean verdict or the facts a kept check holds.
    pub fn keeps_check(&self) -> bool {
        matches!(
            self,
            Command::Run {
                gate: Gate::Checked,
                ..
            } | Command::Explore {
                gate: Gate::Checked,
                ..
            } | Command::Test { .. }
                | Command::Build { .. }
                | Command::Check { explain: None }
        )
    }

    /// The threads the command runs its work on: an exploration's `--jobs`, one otherwise
    /// (`par` runs on the interpreter's simulated threads, a native build in child processes).
    pub fn threads(&self) -> usize {
        match self {
            Command::Explore { budget, .. }
            | Command::Test {
                runner: TestRunner::Explore,
                budget,
                ..
            } => budget.jobs,
            Command::Test {
                runner: TestRunner::Run | TestRunner::Native,
                ..
            }
            | Command::Check { .. }
            | Command::Elaborate
            | Command::Run { .. }
            | Command::Kernel { .. }
            | Command::Interface(_)
            | Command::Build { .. }
            | Command::Query(_)
            | Command::Diagnostics(_) => 1,
        }
    }
}

/// Runs `cmd` over `an`, whose files are in `packages` (`Packages::of`), printing what `weir`
/// prints to `out` and `err`, its diagnostics in `layout`.
pub fn run(
    an: &Analysis,
    packages: &Packages,
    cmd: &Command,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    drive(an, packages, cmd, layout, out, err, &mut None)
}

/// Ends a one-shot `weir` process with `status` once its command has run (`run`): `out` and
/// `err` flushed, and `analysis`, what the command read, never freed. Freeing an analysis walks
/// its whole heap, which a process about to exit hands back to the system at once (rustc,
/// clang's `-disable-free` and Go's compiler skip it too). Only `main`'s command thread ends
/// so: a library caller, a test, the language server and the playground reuse the process.
pub fn conclude(status: Exit, analysis: Analysis, out: &mut dyn Write, err: &mut dyn Write) -> ! {
    // A stream that cannot take the rest stays as a normal exit would leave it.
    let _ = (out.flush(), err.flush());
    let _unfreed = analysis;
    if status == Exit::BrokenPipe {
        die_by_sigpipe();
    }
    std::process::exit(i32::from(status.code()))
}

/// Ends the process by SIGPIPE, its default action given back (Rust's runtime ignores it), as a
/// C program writing to a pipe nobody reads ends; 141 if the signal returns.
fn die_by_sigpipe() {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            // C's `signal(2)` and `raise(3)`.
            fn signal(signum: i32, handler: usize) -> usize;
            fn raise(signum: i32) -> i32;
        }
        const SIGPIPE: i32 = 13;
        const SIG_DFL: usize = 0;
        // SAFETY: both are glibc's, take integers and touch no Rust state; the process ends.
        unsafe {
            signal(SIGPIPE, SIG_DFL);
            raise(SIGPIPE);
        }
    }
}

/// Whether the process started with SIGPIPE ignored (`trap '' PIPE`, a supervisor), which
/// `weir`'s `main` records before Rust's runtime ignores the signal itself: a pipe nobody reads
/// is then an ordinary failure, as a C tool's `EPIPE` is (decision 14697).
static SIGPIPE_IGNORED_AT_START: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Records that the process started with SIGPIPE ignored (`main`, before any command runs).
pub fn sigpipe_ignored_at_start() {
    SIGPIPE_IGNORED_AT_START.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The status of a run that ended `exit` once writing its output failed with `e` (decision
/// 14690): a run that would end 0 fails, by SIGPIPE for a pipe nobody reads (`conclude`) unless
/// the process started with SIGPIPE ignored, else as a halt naming the error on stderr, as a
/// native binary's root does; any other status stands.
fn lost_output(e: &std::io::Error, exit: Exit, err: &mut dyn Write) -> Exit {
    if exit.code() != 0 {
        return exit;
    }
    if e.kind() == std::io::ErrorKind::BrokenPipe
        && !SIGPIPE_IGNORED_AT_START.load(std::sync::atomic::Ordering::Relaxed)
    {
        return Exit::BrokenPipe;
    }
    let _ = writeln!(err, "weir: standard output: {e}");
    Exit::Failed
}

/// What a command printed, stdout and stderr in the order it wrote them, as a terminal shows
/// them.
pub struct Printed {
    pub exit: Exit,
    pub text: String,
    /// The exploration `weir explore` ran.
    pub explored: Option<Exploration>,
}

/// `run`, its output kept.
pub fn printed(an: &Analysis, packages: &Packages, cmd: &Command, layout: Layout) -> Printed {
    /// One of two writers into one buffer.
    struct Merged<'a>(&'a std::cell::RefCell<Vec<u8>>);
    impl Write for Merged<'_> {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.borrow_mut().write(bytes)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let text = std::cell::RefCell::default();
    let mut explored = None;
    let (out, err) = (&mut Merged(&text), &mut Merged(&text));
    let exit = drive(an, packages, cmd, layout, out, err, &mut explored);
    let text = String::from_utf8(text.into_inner()).expect("weir prints UTF-8");
    Printed {
        exit,
        text,
        explored,
    }
}

fn drive(
    an: &Analysis,
    packages: &Packages,
    cmd: &Command,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
    explored: &mut Option<Exploration>,
) -> Exit {
    command(an, packages, cmd, layout, out, err, explored).unwrap_or_else(|mut ds| {
        hint_library(an, &mut ds);
        print(&ds, layout, an.sources(), err);
        Exit::Diagnostics
    })
}

/// Prints `ds`, whose positions `sm` reads, in `layout`.
fn print(ds: &[Diagnostic], layout: Layout, sm: &SourceMap, err: &mut dyn Write) {
    let _ = write!(err, "{}", diagnostics::render(ds, layout, sm));
    // `main` buffers `err`: a warning is shown before the run it precedes prints anything.
    let _ = err.flush();
}

/// A refused file with no `main` says what it is run with instead: `weir test` when it has
/// `#[test]` functions, `weir check --lib` when it has `pub` items.
fn hint_library(an: &Analysis, ds: &mut [Diagnostic]) {
    const NO_MAIN: &str = "no `main` function";
    let entry = an.entry_file();
    let hint = an.program().ok().and_then(|p| {
        let mut fns = p.fns.iter().filter(|f| f.span.file == entry);
        if fns.clone().any(|f| f.test) {
            Some("this file has `#[test]` functions: weir test")
        } else {
            let consts = p.consts.iter().filter(|c| c.span.file == entry);
            (fns.any(|f| f.public) || consts.clone().any(|c| c.public))
                .then_some("a library module: weir check --lib")
        }
    });
    let Some(hint) = hint else { return };
    for d in ds.iter_mut().filter(|d| d.message == NO_MAIN) {
        d.message = format!("{NO_MAIN} ({hint})");
    }
}

/// `run`'s command; `Err` holds the diagnostics that refuse the program.
/// The capability parameters R-UnusedCap reports in `an`'s check, none when it has no check.
fn unused_caps(an: &Analysis) -> Vec<crate::syntax::Span> {
    an.report().map_or_else(
        |_| Vec::new(),
        |r| {
            (r.diags.iter())
                .filter(|d| d.rule == crate::check::Rule::UnusedCap)
                .map(|d| d.span)
                .collect()
        },
    )
}

fn command(
    an: &Analysis,
    packages: &Packages,
    cmd: &Command,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
    explored: &mut Option<Exploration>,
) -> Result<Exit, Vec<Diagnostic>> {
    // The check this binary kept of the program (`Analysis::load_kept`), if any: the packages'
    // diagnostics then need no check either.
    let kept = an.kept();
    // The packages' diagnostics, for the commands that check the program and print a result
    // from it.
    let pkg = match cmd {
        Command::Elaborate | Command::Kernel { .. } | Command::Diagnostics(Scope::Elaboration) => {
            Vec::new()
        }
        _ if kept.is_some() => packages.kept_diagnostics(an),
        _ => packages.diagnostics(an),
    };
    let sources = an.sources();
    let print = |ds: &[Diagnostic], err: &mut dyn Write| print(ds, layout, sources, err);
    let entry = sources.name(an.entry_file());
    if let Command::Diagnostics(scope) = cmd {
        let mut ds = diagnostics::reported(an, *scope, &pkg);
        if *scope == Scope::Check {
            hint_library(an, &mut ds);
        }
        let _ = writeln!(out, "{}", diagnostics::document(&ds));
        return Ok(any(ds.iter().any(Diagnostic::is_error)));
    }
    if let Command::Test {
        runner,
        budget,
        limits,
        coins,
        filter,
    } = cmd
    {
        let runs = TestCmd {
            runner: *runner,
            budget: *budget,
            limits: *limits,
            chosen: Chosen { coins, filter },
        };
        let checked = Checked { pkg: &pkg, kept };
        return Ok(test(an, packages, checked, runs, layout, out, err));
    }
    let Ok(prog) = an.program() else {
        // `weir check` reports what of a rejected program is still checked too (surface.md §1
        // "Errors of every phase"); a command that would run or print it, its errors.
        let scope = match cmd {
            Command::Check { .. } => Scope::Check,
            _ => Scope::Elaboration,
        };
        print(&diagnostics::collect(an, scope), err);
        return Ok(Exit::Diagnostics);
    };
    // Every diagnostic `weir check` reports (`ds`), refusing the program when one is an error; a
    // program with warnings alone has them printed and proceeds (design decision 91).
    let refuse = |ds: Vec<Diagnostic>, err: &mut dyn Write| match ds {
        ds if ds.iter().any(Diagnostic::is_error) => Err(ds),
        warnings => {
            print(&warnings, err);
            Ok(())
        }
    };
    let hit = kept.is_some();
    let checked = |err: &mut dyn Write| {
        if hit {
            return refuse(diagnostics::reported_clean(an, &pkg), err);
        }
        let ds = diagnostics::reported(an, Scope::Check, &pkg);
        if ds.is_empty() {
            an.keep();
        }
        refuse(ds, err)
    };
    // The elaboration's warnings, printed by a command that does not check the program.
    let warn = |err: &mut dyn Write| print(&diagnostics::collect(an, Scope::Elaboration), err);
    // The index a run of the program reads: once its check is clean (the check an earlier run
    // kept, or one kept for a later run when it reports nothing), or unchecked.
    let index = |gate: Gate, err: &mut dyn Write| match gate {
        Gate::Checked => {
            checked(err).map(|()| kept.unwrap_or_else(|| an.accepted().expect("accepted")))
        }
        Gate::Unchecked if pkg.is_empty() => {
            warn(err);
            Ok(an.unchecked_index().expect("parsed"))
        }
        Gate::Unchecked => Err(pkg.clone()),
    };
    Ok(match cmd {
        Command::Diagnostics(_) | Command::Test { .. } => unreachable!("answered above"),
        Command::Elaborate => {
            warn(err);
            let _ = write!(out, "{}", crate::print::program(prog));
            Exit::Ok
        }
        Command::Check {
            explain: Some(line),
        } => {
            let ex = an.explain(*line).expect("parsed");
            warn(err);
            let _ = write!(out, "{ex}");
            print(&pkg, err);
            any(!ex.diags().is_empty() || !pkg.is_empty())
        }
        Command::Check { explain: None } => {
            checked(err).map_err(|mut ds| {
                hint_library(an, &mut ds);
                ds
            })?;
            let _ = writeln!(out, "ok");
            Exit::Ok
        }
        Command::Run {
            gate,
            coins,
            explain,
            trace,
            limits,
        } => {
            let idx = index(*gate, err)?;
            let r = match *trace {
                None => interp::run_path(&idx, "main", *limits, Forced::Path(coins), None).0,
                Some(max) => {
                    let mut cut = 0u64;
                    let mut sink = |s: &Step<'_>| {
                        if s.n > max {
                            cut += 1;
                        } else {
                            let _ = writeln!(err, "{}", sources.show(s));
                        }
                    };
                    let forced = Forced::Path(coins);
                    let (r, _) = interp::run_path(&idx, "main", *limits, forced, Some(&mut sink));
                    if cut > 0 {
                        let _ = writeln!(err, "… {cut} more steps");
                    }
                    r
                }
            };
            if *explain {
                let forced = Forced::Path(coins);
                let (_, explained) = interp::explain_path(&idx, "main", *limits, forced);
                let _ = writeln!(out, "{}", sources.show(&explained));
            }
            let compiled = match gate {
                Gate::Checked => Some("weir build -O"),
                Gate::Unchecked => None,
            };
            let shown = writeln!(out, "{}", sources.show(&interp::Compiled(&r, compiled)));
            match shown.and_then(|()| out.flush()) {
                Ok(()) => r.exit_code(),
                Err(e) => lost_output(&e, r.exit_code(), err),
            }
        }
        Command::Explore {
            gate,
            budget,
            limits,
            reduction,
            conform,
            stop_on,
        } => {
            if *conform {
                // Before `index` checks: the graph and the report from one check pass.
                an.run_graph().expect("parsed");
            }
            let idx = index(*gate, err)?;
            let mut walk = crate::conform::Walk::default();
            let walked = conform.then_some(&mut walk);
            let (limits, budget, reduction) = (*limits, *budget, *reduction);
            let ex = interp::explore_on(&idx, "main", limits, budget, reduction, walked, *stop_on);
            let _ = writeln!(out, "{}", sources.show(&ex));
            let mut exit = ex.exit_code();
            if *conform {
                let misses = walk.misses(an.run_graph().expect("parsed"));
                for m in &misses {
                    let _ = writeln!(out, "unconformed: {}", sources.show(m));
                }
                if exit == Exit::Ok && !misses.is_empty() {
                    exit = Exit::Unconformed;
                }
            }
            *explored = Some(ex);
            exit
        }
        Command::Kernel { coverage: true } => {
            warn(err);
            let cov = crate::kernel::coverage(
                prog,
                sources,
                &unused_caps(an),
                an.report().ok().map(|r| &r.literals),
            );
            let _ = write!(out, "{}", cov.render(sources));
            Exit::Ok
        }
        Command::Kernel { coverage: false } => {
            warn(err);
            match crate::kernel::export(
                prog,
                sources,
                &unused_caps(an),
                an.report().ok().map(|r| &r.literals),
            ) {
                Ok(json) => {
                    let _ = writeln!(out, "{json}");
                    Exit::Ok
                }
                Err(reason) => {
                    let _ = writeln!(err, "outside the fragment: {}", sources.show(&reason));
                    Exit::Refused
                }
            }
        }
        Command::Interface(IfaceMode::Bless) => {
            if packages.is_empty() {
                let _ = writeln!(
                    err,
                    "weir: `--bless` writes a package's `.iface` files, and no `{MANIFEST}` is above {entry}"
                );
                return Ok(Exit::Refused);
            }
            // Blessing is what clears R-Interface diagnostics; any other error refuses it.
            let ds = diagnostics::reported(an, Scope::Check, &pkg);
            let blocks =
                |d: &Diagnostic| d.is_error() && d.code != Code::Package(PackageRule::Interface);
            if ds.iter().any(blocks) {
                return Err(ds);
            }
            print(
                &ds.into_iter().filter(|d| !d.is_error()).collect::<Vec<_>>(),
                err,
            );
            match packages.bless(an) {
                Ok(ifaces) => {
                    if ifaces.is_empty() {
                        let _ = writeln!(out, "no `.iface` to write for {entry}");
                    }
                    for (path, written) in ifaces {
                        let _ = match written {
                            true => writeln!(out, "wrote {}", path.display()),
                            false => writeln!(out, "{} is current", path.display()),
                        };
                    }
                    Exit::Ok
                }
                Err(e) => {
                    let _ = writeln!(err, "weir: {e}");
                    Exit::Refused
                }
            }
        }
        Command::Interface(IfaceMode::Print) => {
            checked(err)?;
            let _ = write!(out, "{}", query::interfaces(an).expect("parsed"));
            Exit::Ok
        }
        Command::Interface(IfaceMode::Check(against)) => {
            checked(err)?;
            interface_check(an, against, out, err)
        }
        Command::Interface(IfaceMode::Diff(base)) => {
            checked(err)?;
            interface_diff(an, base, base, cmd.load_options(true), layout, out, err)
        }
        Command::Interface(IfaceMode::Since(rev)) => {
            checked(err)?;
            interface_since(an, rev, cmd.load_options(true), layout, out, err)
        }
        Command::Interface(IfaceMode::Blame(item)) => {
            checked(err)?;
            interface_blame(an, item, cmd.load_options(true), layout, out, err)
        }
        Command::Build {
            args,
            emit_llvm,
            instances,
            cost,
            out: path,
            manifest,
        } => {
            let idx = index(Gate::Checked, err)?;
            let opts = BuildOpts {
                cost: cost.is_some(),
                ..args.opts()
            };
            let reports = Reports {
                instances: *instances,
                cost: *cost,
                load: if manifest.is_none() {
                    an.kept_key()
                } else {
                    None
                },
            };
            if *emit_llvm {
                return Ok(emit(
                    &idx,
                    opts,
                    reports,
                    path.as_deref(),
                    sources,
                    out,
                    err,
                ));
            }
            let origin = |file: FileId| {
                if prog.library(file) {
                    Origin::Std
                } else if packages.own(an, file) {
                    Origin::Program
                } else {
                    Origin::Dependency
                }
            };
            let weir = version();
            let about = About {
                sources,
                entry: an.entry_file(),
                package: packages.package_name(an.entry_file()),
                weir: &weir,
                origin: &origin,
            };
            let manifest = manifest.as_deref().map(|m| (m, &about));
            build(
                &idx,
                opts,
                reports,
                path.as_deref(),
                manifest,
                sources,
                (out, err),
            )
        }
        Command::Query(q) => match pkg.is_empty().then(|| query::answer(an, q)) {
            Some(Ok(text)) => {
                warn(err);
                let _ = write!(out, "{text}");
                Exit::Ok
            }
            Some(Err(Refusal::Unknown(msg))) => {
                let _ = writeln!(err, "{entry}: {msg}");
                Exit::Refused
            }
            None | Some(Err(Refusal::Diagnostics(_))) => {
                return Err(diagnostics::reported(an, Scope::Check, &pkg));
            }
        },
    })
}

/// `weir test`'s options: how each test runs, and which do.
struct TestCmd<'a> {
    runner: TestRunner,
    budget: ExploreBudget,
    limits: Limits,
    chosen: Chosen<'a>,
}

/// What a command reads of the program's check before it runs: the packages' diagnostics
/// (`pkg`), and the check this binary kept of the program (`Analysis::kept`), if any.
struct Checked<'a> {
    pkg: &'a [Diagnostic],
    kept: Option<Index<'a>>,
}

/// `weir test`: every diagnostic `weir check` reports, in `layout`, then the tests
/// (`run_tests`). A rejected program runs the tests its errors leave clean, when its Core W
/// holds every test (`runnable::around`), and exits 1 however they end.
fn test(
    an: &Analysis,
    packages: &Packages,
    Checked { pkg, kept }: Checked<'_>,
    TestCmd {
        runner,
        budget,
        limits,
        chosen,
    }: TestCmd<'_>,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    // A kept check reported nothing; else the check, kept for a later run when it reports
    // nothing.
    let ds = match kept {
        Some(_) => diagnostics::reported_clean(an, pkg),
        None => diagnostics::reported(an, Scope::Check, pkg),
    };
    if kept.is_none() && ds.is_empty() {
        an.keep();
    }
    let rejected = ds.iter().any(Diagnostic::is_error);
    print(&ds, layout, an.sources(), err);
    // Before the test lines, which name the errors: stderr is buffered to the end (main.rs).
    let _ = err.flush();
    let around = match rejected {
        true => match runnable::around(an, &ds) {
            Some(around) => Some(around),
            None => return Exit::Diagnostics,
        },
        false => None,
    };
    let accepted;
    let idx = match &around {
        Some(around) => around.index(),
        None => {
            accepted = kept.unwrap_or_else(|| an.accepted().expect("accepted"));
            &accepted
        }
    };
    let sources = an.sources();
    let own = |span: Span| packages.own(an, sources.range(span).0);
    let cases = doc_cases(an, packages);
    let runs = match runner {
        TestRunner::Native => DocRuns::Skipped("--native"),
        TestRunner::Explore => DocRuns::Skipped("--explore"),
        TestRunner::Run if !chosen.coins.is_empty() => DocRuns::Skipped("--coins"),
        TestRunner::Run if rejected => DocRuns::Blocked,
        TestRunner::Run => DocRuns::Run(limits),
    };
    let tested = Tested {
        idx,
        around: around.as_ref(),
        sources,
        own: &own,
        docs: Docs {
            cases: &cases,
            runs,
            layout,
        },
    };
    let ran = match runner {
        TestRunner::Native => run_tests(tested, chosen, out, err, |name, path, err| {
            native_test(idx, name, path, sources, err)
        }),
        TestRunner::Run | TestRunner::Explore => {
            let explore = runner == TestRunner::Explore;
            // Kept outcomes of an accepted program's runs, never of explorations.
            let memo = match (explore, &around) {
                (false, None) => test_runs::Memo::new(idx, limits, an.kept_key()),
                _ => None,
            };
            run_tests(tested, chosen, out, err, |name, path, _| {
                Ok(interpreted_test(
                    idx,
                    name,
                    path,
                    explore,
                    budget,
                    limits,
                    sources,
                    memo.as_ref(),
                ))
            })
        }
    };
    match rejected {
        true => Exit::Diagnostics,
        false => ran,
    }
}

/// Exit 1 when there are diagnostics, else 0.
fn any(diagnostics: bool) -> Exit {
    match diagnostics {
        true => Exit::Diagnostics,
        false => Exit::Ok,
    }
}

/// How one test ended, worst last: `weir test` exits with the worst one's code.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TestEnd {
    /// Every run ended in an outcome value.
    Passed,
    /// A run or the exploration's budget ran out first, and no run failed.
    Inconclusive,
    /// A run ended in an unwind or a halt.
    Failed,
    /// A run ended in a violation (or, never on a checked program, ill-formed).
    Violation(Exit),
    /// A doc test's program does not check as its block says it does.
    Refused,
}

impl TestEnd {
    fn of_run(r: &interp::RunResult) -> TestEnd {
        match r {
            interp::RunResult::Outcome {
                outcome: interp::Outcome::Value(_),
                ..
            } => TestEnd::Passed,
            interp::RunResult::Outcome { .. } => TestEnd::Failed,
            interp::RunResult::Inconclusive { .. } => TestEnd::Inconclusive,
            interp::RunResult::Violation(_) | interp::RunResult::IllFormed(_) => {
                TestEnd::Violation(r.exit_code())
            }
        }
    }

    /// A doc test's end, from the exit `doc::test::judge` gives it.
    fn of_doc(exit: Exit) -> TestEnd {
        match exit {
            Exit::Ok => TestEnd::Passed,
            Exit::Inconclusive => TestEnd::Inconclusive,
            Exit::Diagnostics => TestEnd::Refused,
            Exit::Violation | Exit::IllFormed => TestEnd::Violation(exit),
            _ => TestEnd::Failed,
        }
    }

    fn of_exploration(ex: &Exploration) -> TestEnd {
        let failed = (ex.outcomes.iter()).any(|(o, ..)| !matches!(o, interp::Outcome::Value(_)));
        match (&ex.stopped, ex.exit_code()) {
            (Some(s), _) => TestEnd::Violation(s.reason.exit_code()),
            _ if failed => TestEnd::Failed,
            (None, Exit::Ok) => TestEnd::Passed,
            (None, _) => TestEnd::Inconclusive,
        }
    }

    /// A native test binary's `--report` run: its outcome line is the run's outcome, as `weir
    /// run` prints one (`outcome: value …`, `unwind`, `halt`, or `inconclusive` for a deadlock
    /// or the simulated device's memory limit), and its exit status the one that outcome ends
    /// with (`native::report_status`); a binary that ends otherwise (a signal) failed.
    fn of_native(out: &Output) -> TestEnd {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let accounted = crate::native::report_status(&stdout) == out.status.code();
        match stdout.lines().find_map(|l| l.strip_prefix("outcome: ")) {
            Some(r) if accounted && r.starts_with("value ") => TestEnd::Passed,
            Some(r) if accounted && r.starts_with("inconclusive ") => TestEnd::Inconclusive,
            _ => TestEnd::Failed,
        }
    }

    fn exit(self) -> Exit {
        match self {
            TestEnd::Passed => Exit::Ok,
            TestEnd::Inconclusive => Exit::Inconclusive,
            TestEnd::Failed => Exit::Failed,
            TestEnd::Violation(code) => code,
            TestEnd::Refused => Exit::Diagnostics,
        }
    }
}

/// One test's end, what its run printed, and, explored, how many paths it ran.
type TestRun = (TestEnd, String, Option<usize>);

/// Which tests `weir test` runs and on which paths: `--filter`'s texts and `--coins`' paths.
#[derive(Clone, Copy)]
struct Chosen<'a> {
    coins: &'a [(String, CoinPath)],
    filter: &'a [String],
}

/// The program `weir test` runs the tests of: what their runs read, and, when it has errors,
/// which tests they leave clean (`runnable`).
#[derive(Clone, Copy)]
struct Tested<'t, 'a> {
    idx: &'t Index<'a>,
    around: Option<&'t Around<'a>>,
    sources: &'t SourceMap,
    /// Whether a test at that span is one of the program's own package's.
    own: &'t dyn Fn(Span) -> bool,
    /// The doc tests of its own files, and whether they run.
    docs: Docs<'t>,
}

/// A doc test of the program `weir test` tests (`doc::test`): how its line names it
/// (`geo::area (geo.weir:3)`), where its program is loaded from, and its file as shown.
struct DocCase {
    shown: String,
    entry: String,
    file: String,
    test: crate::doc::test::DocTest,
}

/// The doc tests of the program `weir test` tests, and the layout their failures' diagnostics
/// are printed in.
#[derive(Clone, Copy)]
struct Docs<'t> {
    cases: &'t [DocCase],
    runs: DocRuns,
    layout: Layout,
}

/// Whether `weir test` runs the doc tests: each once on the interpreter within these limits,
/// none in a program with errors, or none under this flag, whose runs are not `weir run`'s.
#[derive(Clone, Copy)]
enum DocRuns {
    Run(Limits),
    Blocked,
    Skipped(&'static str),
}

/// The doc tests of the program's own files (`Packages::own`), file by file in program order,
/// each loaded from an entry beside its file's modules: at its package's root, else in its
/// file's directory, named `main.weir` (`main_.weir` when a file of that name is there).
fn doc_cases(an: &Analysis, packages: &Packages) -> Vec<DocCase> {
    use crate::surface::Loader as _;
    let Some(el) = an.elaboration() else {
        return Vec::new();
    };
    let sources = an.sources();
    let mut out = Vec::new();
    // std is never the program's own, though `Packages::own` reads that from the program, which
    // a program with errors may not have.
    let own = |f: &&crate::surface::SourceFile| {
        packages.own(an, f.id) && !crate::stdlib::is_std(std::path::Path::new(&f.name))
    };
    for f in (el.files.iter()).filter(own) {
        let Some(text) = sources.text(f.id) else {
            continue;
        };
        let path = std::path::Path::new(&f.name);
        let dir = path.parent().unwrap_or(std::path::Path::new(""));
        let module = match f.module.is_empty() {
            false => f.module.join("::"),
            true => (path.file_stem()).map_or_else(String::new, |s| s.to_string_lossy().into()),
        };
        let tests = crate::doc::test::tests(text, &module);
        if tests.is_empty() {
            continue;
        }
        // A tree's own copy of std (`weir test std/map.weir`) is the std package on disk: its
        // doc tests load from the directory above it, where `use std::…` names the embedded std
        // alone, as a program outside std does.
        // (`p.root` may be relative, `.` inside `std/`, so the directory above is `p.root/..`.)
        let root = crate::package::FsLoader
            .package(dir)
            .map(|p| match p.name.as_str() {
                crate::stdlib::NAME => p.root.join(".."),
                _ => p.root,
            });
        // From `.` the entry would read `./main.weir` and its imports `./x.weir`, where `weir
        // run main.weir` prints `x.weir`.
        let at = root.as_deref().unwrap_or(dir);
        let at = at.strip_prefix(".").unwrap_or(at);
        let mut stem = "main".to_string();
        while at.join(format!("{stem}.weir")).exists() {
            stem.push('_');
        }
        let entry = (at.join(format!("{stem}.weir")))
            .to_string_lossy()
            .into_owned();
        let file = sources.name(f.id);
        out.extend(tests.into_iter().map(|test| DocCase {
            shown: format!("{} ({file}:{})", test.item, test.line),
            entry: entry.clone(),
            file: file.to_string(),
            test,
        }));
    }
    out
}

/// `weir test`: runs each `#[test]` of the program's own files (`Packages::own`: its package's,
/// never a dependency's) with `run`, in program order, and prints `test <name>: ok` or its
/// result; a failing test does not stop the others (systems.md §13.1). In a program with errors
/// a test whose reach they touch is not run, and its line says which error blocks it. `run`
/// answers an exit code instead when the test cannot be run at all, which ends the command (a
/// test outside the native slice, a failed clang). Under a filter only the tests whose printed
/// name contains one of its texts run, and the summary counts the others. Each test runs with
/// the choices `coins` gives its printed name, else on its default path; a filter no test
/// matches, and a name that is no test or one the filter leaves out, exit 2 before any test runs.
/// Then the doc tests (`doc::test::judge`), each printing `doc <name>: ok` or its failure,
/// counted in the summary unless `docs` skips them, which it then says.
fn run_tests(
    Tested {
        idx,
        around,
        sources,
        own,
        docs,
    }: Tested<'_, '_>,
    Chosen { coins, filter }: Chosen<'_>,
    out: &mut dyn Write,
    err: &mut dyn Write,
    mut run: impl FnMut(&str, &CoinPath, &mut dyn Write) -> Result<TestRun, Exit>,
) -> Exit {
    // The tests the program declares: those its Core W holds, then those its elaboration removed.
    let kept = (idx.program().fns.iter())
        .filter(|f| f.test && own(f.span))
        .map(|f| {
            let name = f.name.as_str();
            let shown = sources.surface_name(name).unwrap_or(name);
            (shown, Listed::Kept(name, f.span.item))
        });
    let removed = (around.into_iter())
        .flat_map(|a| a.removed_tests())
        .filter(|r| own(r.at))
        .map(|r| (r.path.as_str(), Listed::Removed(r.blocked)));
    let all: Vec<(&str, Listed<'_>)> = kept.chain(removed).collect();
    let selected = |s: &str| filter.is_empty() || filter.iter().any(|f| s.contains(f.as_str()));
    let tests: Vec<(&str, Listed<'_>)> =
        (all.iter().copied()).filter(|(s, _)| selected(s)).collect();
    let doc_tests: Vec<&DocCase> = (docs.cases.iter()).filter(|d| selected(&d.shown)).collect();
    if !filter.is_empty() && tests.is_empty() && doc_tests.is_empty() {
        let _ = writeln!(err, "weir: `--filter` matches no test of the program");
        return Exit::Refused;
    }
    if let Some((n, _)) = coins
        .iter()
        .find(|(n, _)| tests.iter().all(|(s, _)| s != n))
    {
        let _ = match all.iter().any(|(s, _)| s == n) {
            true => writeln!(
                err,
                "weir: `--coins` names test `{n}`, which `--filter` leaves out"
            ),
            false => writeln!(
                err,
                "weir: `--coins` names `{n}`, which is no test of the program"
            ),
        };
        return Exit::Refused;
    }
    let mut verdicts = around.map(|a| {
        let items: Vec<ItemId> = (tests.iter())
            .filter_map(|(_, l)| match l {
                Listed::Kept(_, i) => Some(*i),
                Listed::Removed(_) => None,
            })
            .collect();
        a.verdicts(&items).into_iter()
    });
    let mut worst = TestEnd::Passed;
    let default = CoinPath::default();
    let (mut passed, mut not_run) = (0, 0);
    for &(shown, listed) in &tests {
        let verdict = match listed {
            Listed::Removed(b) => Verdict::NotRun(b),
            Listed::Kept(..) => (verdicts.as_mut()).map_or(Verdict::Runs, |v| {
                v.next().expect("a verdict per kept test")
            }),
        };
        let name = match (verdict, listed) {
            (Verdict::NotRun(b), _) => {
                let a = around.expect("a test is blocked only around errors");
                let _ = writeln!(out, "test {shown}: not run: {}", blocked(a, b, sources));
                not_run += 1;
                continue;
            }
            (Verdict::Runs, Listed::Kept(name, _)) => name,
            (Verdict::Runs, Listed::Removed(_)) => unreachable!("a removed test is blocked"),
        };
        let path = coins.iter().find(|(n, _)| n == shown);
        let (end, text, paths) = match run(name, path.map_or(&default, |(_, p)| p), err) {
            Ok(r) => r,
            Err(code) => return code,
        };
        worst = worst.max(end);
        let _ = match (end, paths) {
            (TestEnd::Passed, None) => writeln!(out, "test {shown}: ok"),
            (TestEnd::Passed, Some(n)) => writeln!(out, "test {shown}: ok, {n} paths"),
            _ => writeln!(
                out,
                "test {shown}: FAILED\n  {}",
                text.replace('\n', "\n  ")
            ),
        };
        passed += usize::from(end == TestEnd::Passed);
    }
    let mut listed = tests.len();
    let mut docs_listed = 0;
    match docs.runs {
        DocRuns::Skipped(_) => {}
        DocRuns::Blocked => {
            for d in &doc_tests {
                let _ = writeln!(out, "doc {}: not run: the program has errors", d.shown);
            }
            not_run += doc_tests.len();
            docs_listed = doc_tests.len();
        }
        DocRuns::Run(limits) => {
            for d in &doc_tests {
                let at = crate::doc::test::Placement {
                    entry: &d.entry,
                    file: &d.file,
                    layout: docs.layout,
                };
                let loader = &crate::package::FsLoader;
                let judged = crate::doc::test::judge(&d.test, &at, loader, limits);
                let end = TestEnd::of_doc(judged.exit);
                worst = worst.max(end);
                let _ = match end {
                    TestEnd::Passed => writeln!(out, "doc {}: ok", d.shown),
                    _ => writeln!(
                        out,
                        "doc {}: FAILED\n  {}",
                        d.shown,
                        judged.report.trim_end().replace('\n', "\n  ")
                    ),
                };
                passed += usize::from(end == TestEnd::Passed);
            }
            docs_listed = doc_tests.len();
        }
    }
    listed += docs_listed;
    let doc = match docs_listed {
        0 => String::new(),
        d => format!(" ({d} doc)"),
    };
    let _ = write!(
        out,
        "{listed} tests{doc}: {passed} passed, {} failed",
        listed - passed - not_run
    );
    if not_run > 0 {
        let _ = write!(out, ", {not_run} not run");
    }
    if let DocRuns::Skipped(flag) = docs.runs
        && !doc_tests.is_empty()
    {
        let _ = write!(out, ", {} doc tests not run under {flag}", doc_tests.len());
    }
    let filtered = all.len() + docs.cases.len() - tests.len() - doc_tests.len();
    let _ = match filter.is_empty() {
        true => writeln!(out),
        false => writeln!(out, ", {filtered} filtered out"),
    };
    worst.exit()
}

/// A test the program declares: one its Core W holds, by its Core W name and item, or one the
/// elaboration removed, with what blocks it.
#[derive(Clone, Copy)]
enum Listed<'t> {
    Kept(&'t str, ItemId),
    Removed(Blocked),
}

/// Why a test is not run, as its line says: the error that blocks it, and the item it reaches
/// that error through.
fn blocked(around: &Around<'_>, b: Blocked, sources: &SourceMap) -> String {
    let item = |i: ItemId| {
        let n = around.name(i);
        sources.surface_name(n).unwrap_or(n)
    };
    match (around.cause(b.cause), b.through) {
        (Cause::Error { code, at }, Through::Program) => format!(
            "the program has an error no test runs around: {} at {at}",
            code.name()
        ),
        (Cause::Error { code, at }, Through::Itself) => {
            format!("it has an error: {} at {at}", code.name())
        }
        (Cause::Error { code, at }, Through::Item(i)) => format!(
            "it reaches `{}`, which has an error: {} at {at}",
            item(i),
            code.name()
        ),
        (Cause::BodyLeftOut, Through::Itself) => {
            "the errors above left it without its body".to_string()
        }
        (Cause::BodyLeftOut, Through::Item(i)) => format!(
            "it reaches `{}`, which the errors above left without its body",
            item(i)
        ),
        (Cause::Removed, Through::Itself) => "the errors above removed it".to_string(),
        (Cause::Removed, Through::Program) => {
            "the errors above removed declarations, so a name may resolve to another item"
                .to_string()
        }
        (Cause::BodyLeftOut, Through::Program) | (Cause::Removed, Through::Item(_)) => {
            unreachable!("a body left out is an item's, a removal the program's")
        }
    }
}

/// How a kept run ended, from a test's end; `None` for an end no run has.
fn kept_end(end: TestEnd) -> Option<test_runs::End> {
    Some(match end {
        TestEnd::Passed => test_runs::End::Passed,
        TestEnd::Inconclusive => test_runs::End::Inconclusive,
        TestEnd::Failed => test_runs::End::Failed,
        TestEnd::Violation(Exit::Violation) => test_runs::End::Violation,
        TestEnd::Violation(Exit::IllFormed) => test_runs::End::IllFormed,
        TestEnd::Violation(_) | TestEnd::Refused => return None,
    })
}

/// A test's end, from how its kept run ended.
fn test_end(end: test_runs::End) -> TestEnd {
    match end {
        test_runs::End::Passed => TestEnd::Passed,
        test_runs::End::Inconclusive => TestEnd::Inconclusive,
        test_runs::End::Failed => TestEnd::Failed,
        test_runs::End::Violation => TestEnd::Violation(Exit::Violation),
        test_runs::End::IllFormed => TestEnd::Violation(Exit::IllFormed),
    }
}

/// Runs (or explores) test `name` on the interpreter as the entry of its own run, `coins` its
/// first choices. A run `memo` keeps is read back instead (under debug assertions, run aside
/// and compared), else kept once it ends.
#[expect(
    clippy::too_many_arguments,
    reason = "one test's run and where it is kept"
)]
fn interpreted_test(
    idx: &Index<'_>,
    name: &str,
    coins: &CoinPath,
    explore: bool,
    budget: ExploreBudget,
    limits: Limits,
    sources: &SourceMap,
    memo: Option<&test_runs::Memo<'_, '_>>,
) -> TestRun {
    if explore {
        let ex = interp::explore(idx, name, limits, budget, Reduction::None, None);
        let text = sources.show(&ex).to_string();
        return (TestEnd::of_exploration(&ex), text, Some(ex.paths));
    }
    let key = memo.and_then(|m| Some((m, m.key(name, coins)?)));
    let kept = key.as_ref().and_then(|(m, k)| m.kept(k));
    if let Some(k) = &kept
        && !cfg!(debug_assertions)
    {
        return (test_end(k.end), k.text.clone(), None);
    }
    let r = interp::run_path(idx, name, limits, Forced::Path(coins), None).0;
    let ran = interp::Compiled(&r, Some("weir test --native"));
    let text = sources.show(&ran).to_string();
    let end = TestEnd::of_run(&r);
    match (kept, key, kept_end(end)) {
        (Some(k), _, ended) => {
            let shown = (ended != Some(test_runs::End::Passed)).then_some(text.as_str());
            let read = (k.end != test_runs::End::Passed).then_some(k.text.as_str());
            assert_eq!(
                (Some(k.end), read),
                (ended, shown),
                "the kept run of test `{name}` differs from its run"
            );
        }
        (None, Some((m, k)), Some(ended)) => m.keep(&k, ended, &text),
        (None, _, _) => {}
    }
    (end, text, None)
}

/// `weir test --native`: builds test `name` as a native binary's entry (`-O0`) and runs it once,
/// as its binary runs: on `WEIR_DEVICE`'s backend, with no fuel limit, `coins` its first
/// choices (the binary's `--coins`). A test outside the native slice exits 2 and a clang or I/O
/// failure 7, as `weir build` does, and no later test runs.
fn native_test(
    idx: &Index<'_>,
    name: &str,
    coins: &CoinPath,
    sources: &SourceMap,
    err: &mut dyn Write,
) -> Result<TestRun, Exit> {
    match crate::native::run_test(idx, sources, name, coins, BuildOpts::O0) {
        Ok(out) => {
            let end = TestEnd::of_native(&out);
            let mut text = String::from_utf8_lossy(&out.stdout)
                .trim_end_matches('\n')
                .to_string();
            // A status the outcome line does not account for (a signal) is shown, with stderr.
            if crate::native::report_status(&text).is_none_or(|s| out.status.code() != Some(s)) {
                let stderr = String::from_utf8_lossy(&out.stderr);
                text = format!("{text}\n{}\n{}", out.status, stderr.trim_end());
            }
            Ok((end, text, None))
        }
        Err(BuildError::OutsideSlice(reason)) => {
            let shown = sources.surface_name(name).unwrap_or(name);
            let _ = writeln!(
                err,
                "test {shown}: outside the native slice: {}",
                sources.show(&reason)
            );
            Err(Exit::Refused)
        }
        Err(e) => Err(toolchain(e, sources, err)),
    }
}

/// A failed build's exit: 2 outside the native slice, else 7.
fn toolchain(e: BuildError, sources: &SourceMap, err: &mut dyn Write) -> Exit {
    match e {
        BuildError::OutsideSlice(reason) => {
            let _ = writeln!(err, "outside the native slice: {}", sources.show(&reason));
            Exit::Refused
        }
        BuildError::ClangMissing(msg) | BuildError::CompileFailed(msg) | BuildError::Io(msg) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Toolchain
        }
    }
}

/// `weir interface --check <path>`: `ok` when the `pub` items' interfaces are those of that
/// file, `.iface` text in Core W names as `--bless` writes it (exit 0), else its malformed lines
/// and the difference (exit 6); exit 2 when the file cannot be read.
fn interface_check(an: &Analysis, path: &str, out: &mut dyn Write, err: &mut dyn Write) -> Exit {
    let committed = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            let _ = writeln!(err, "{path}: {e}");
            return Exit::Refused;
        }
    };
    let interfaces = an.interfaces().expect("parsed");
    let reader = crate::check::InterfaceReader::new(an.program().expect("parsed"));
    let order = crate::package::order_by(&reader);
    let holds = crate::check::InterfaceHolds::All;
    let diff = crate::check::interface_diff(&committed, holds, interfaces, Some(&order));
    // A declaration a body stays below is no difference (R-Interface): it may be narrowed.
    let narrowable = |out: &mut dyn Write| {
        if !diff.narrowable.is_empty() {
            let _ = writeln!(
                out,
                "narrowable: these bodies need less than {path} declares:"
            );
            for h in &diff.narrowable {
                let _ = writeln!(out, "{h}");
            }
        }
    };
    if diff.is_empty() {
        let _ = writeln!(out, "ok");
        narrowable(out);
        return Exit::Ok;
    }
    let _ = writeln!(out, "the `pub` interface differs from {path}:");
    for m in &diff.malformed {
        let _ = writeln!(out, "{path}: {m}");
    }
    for h in &diff.hunks {
        let _ = writeln!(out, "{h}");
    }
    narrowable(out);
    Exit::Differs
}

/// Why a base program cannot be compared with.
enum NoBase {
    /// The file or a manifest of its packages cannot be read: the message.
    Unreadable(String),
    /// It has diagnostics, whose positions the program read reads.
    Rejected(Vec<Diagnostic>, Box<Analysis>),
}

/// The program at `path`, loaded as the command's own is (`opts`) and checked: what
/// `--diff`, `--since` and `--blame` compare with.
fn base_program(path: &str, opts: LoadOptions) -> Result<Analysis, NoBase> {
    let src =
        std::fs::read_to_string(path).map_err(|e| NoBase::Unreadable(format!("{path}: {e}")))?;
    checked_program(path, &src, opts)
}

/// The program `src`, read as the file at `path`, loaded as the command's own is (`opts`) and
/// checked.
fn checked_program(path: &str, src: &str, opts: LoadOptions) -> Result<Analysis, NoBase> {
    let was = Analysis::load(path, src, &crate::package::FsLoader, opts);
    let packages = Packages::of(&was).map_err(NoBase::Unreadable)?;
    match diagnostics::reported(&was, Scope::Check, &packages.diagnostics(&was)) {
        ds if !ds.iter().any(Diagnostic::is_error) => Ok(was),
        ds => Err(NoBase::Rejected(ds, Box::new(was))),
    }
}

/// The package at or above the directory of the file at `path`.
fn package_of(path: &str) -> Option<crate::surface::PackageRoot> {
    use crate::surface::Loader;
    let dir = std::path::Path::new(path)
        .parent()
        .unwrap_or(std::path::Path::new(""));
    crate::package::FsLoader.package(dir)
}

/// Every module of the package at `pkg`, checked as one program (`package::whole`), with its
/// manifest's text: what a package's compatibility is of.
fn whole_package(
    pkg: &crate::surface::PackageRoot,
    opts: LoadOptions,
) -> Result<(Analysis, String), NoBase> {
    let loader = crate::package::FsLoader;
    let (entry, src) =
        crate::package::whole(&pkg.root, "interface", &loader).map_err(NoBase::Unreadable)?;
    let path = pkg.root.join(MANIFEST);
    let manifest = std::fs::read_to_string(&path)
        .map_err(|e| NoBase::Unreadable(format!("{}: {e}", path.display())))?;
    Ok((
        checked_program(&entry.to_string_lossy(), &src, opts)?,
        manifest,
    ))
}

/// What a program that could not be compared means: its diagnostics (exit 1, printed in
/// `layout` with a line saying `what` is rejected) or why it could not be read (exit 2).
fn not_compared(e: NoBase, what: &str, layout: Layout, err: &mut dyn Write) -> Exit {
    match e {
        NoBase::Unreadable(e) => {
            let _ = writeln!(err, "{e}");
            Exit::Refused
        }
        NoBase::Rejected(ds, an) => {
            print(&ds, layout, an.sources(), err);
            let _ = writeln!(err, "weir: {what} is rejected");
            Exit::Diagnostics
        }
    }
}

/// `weir interface --diff <base>`: each item that differs from the program at `base`, by class
/// (`capdiff`), then a count naming the base as `shown` and the change's compatibility. When
/// both files are in packages, each package is compared whole, manifest included; a Core W
/// file, which no program imports, gets no compatibility line. Exit 0 unless the change is
/// breaking (exit 6), a version has diagnostics (exit 1, printed) or cannot be read (exit 2).
fn interface_diff(
    an: &Analysis,
    base: &str,
    shown: &str,
    opts: LoadOptions,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use crate::capdiff::{Compat, Subject};
    let entry = an.sources().name(an.entry_file());
    let base_what = format!("the base program {shown}");
    let whole;
    let (subject, was, cur, manifest) =
        match (an.elaboration(), package_of(entry), package_of(base)) {
            (None, ..) => (None, base_program(base, opts), an, None),
            (Some(_), Some(now), Some(then)) => {
                let (cur, text) = match whole_package(&now, opts) {
                    Ok(w) => w,
                    Err(e) => {
                        let what = format!("package `{}`", now.name);
                        return not_compared(e, &what, layout, err);
                    }
                };
                whole = cur;
                let was = whole_package(&then, opts);
                let manifest =
                    (was.as_ref().ok()).and_then(|(_, b)| crate::capdiff::manifest(b, &text));
                let subject = Subject::Package(now.name);
                (Some(subject), was.map(|(a, _)| a), &whole, manifest)
            }
            (Some(_), ..) => {
                let subject = Subject::File(entry.to_string());
                (Some(subject), base_program(base, opts), an, None)
            }
        };
    let was = match was {
        Ok(was) => was,
        Err(e) => return not_compared(e, &base_what, layout, err),
    };
    let mut change = crate::capdiff::diff(&was, cur).expect("both are checked");
    if let Some(m) = manifest {
        change.add(m);
    }
    for m in &change.moved {
        let _ = writeln!(out, "{m}");
    }
    let _ = match change.moved.len() {
        0 => writeln!(out, "no item differs from {shown}"),
        1 => writeln!(out, "1 item differs from {shown}"),
        n => writeln!(out, "{n} items differ from {shown}"),
    };
    if let Some(subject) = &subject {
        let _ = writeln!(out, "{}", crate::capdiff::verdict(&change, subject));
    }
    match change.compat() {
        Compat::Breaking => Exit::Differs,
        Compat::Additive | Compat::Internal => Exit::Ok,
    }
}

/// A failure of git or of the repository asked about: exit 2 when the request names nothing
/// (no repository, no such revision or file), 7 when git or the cache fails; the dependency
/// graph's diagnostics, whose positions `sm` reads, in `layout`.
fn no_repo(
    e: crate::package::FetchError,
    layout: Layout,
    sm: &SourceMap,
    err: &mut dyn Write,
) -> Exit {
    use crate::package::FetchError;
    match e {
        FetchError::Usage(msg) | FetchError::Locked(msg) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Refused
        }
        FetchError::Tool(msg) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Toolchain
        }
        FetchError::Graph(ds) => {
            print(&ds, layout, sm, err);
            Exit::Diagnostics
        }
    }
}

/// `weir interface --since <rev>`: `--diff` against the entry file as revision `rev` of its
/// repository has it, read from that revision's tree in the cache.
fn interface_since(
    an: &Analysis,
    rev: &str,
    opts: LoadOptions,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    let entry = an.sources().name(an.entry_file());
    let base = crate::package::Repo::of(std::path::Path::new(entry))
        .and_then(|repo| repo.file_at(&repo.resolve(rev)?));
    match base {
        Ok(base) => interface_diff(an, &base.to_string_lossy(), rev, opts, layout, out, err),
        Err(e) => no_repo(e, layout, an.sources(), err),
    }
}

/// `weir interface --blame <item>`: the newest commit that moved `item`'s interface, with how
/// it moved (`capdiff::of_item`), found by walking back through the commits that changed a
/// file the program loads today, each revision checked as the working tree is. An interface
/// that differs from the newest such commit's moved in the working tree; one no commit moved
/// was added by the oldest. Exit 1 when a revision on the way is rejected by this `weir`.
fn interface_blame(
    an: &Analysis,
    item: &str,
    opts: LoadOptions,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use std::path::{Path, PathBuf};
    let found = crate::surface::ItemPath::parse(item).and_then(|p| query::item(an, &p));
    let Some(which) = found.map(|i| i.item.clone()) else {
        let _ = writeln!(err, "weir: no item `{item}` with an interface");
        return Exit::Refused;
    };
    let entry = an.sources().name(an.entry_file());
    let history = crate::package::Repo::of(Path::new(entry)).and_then(|repo| {
        let files: Vec<PathBuf> = (an.user_files())
            .filter_map(|(_, path)| repo.relative(Path::new(path)))
            .collect();
        Ok((repo.history(&files)?, repo))
    });
    let (history, repo) = match history {
        Ok(h) => h,
        Err(e) => return no_repo(e, layout, an.sources(), err),
    };
    // The newer of the two states compared: the working tree, then each commit in turn.
    let mut newer: Option<(Analysis, &str)> = None;
    for commit in &history {
        let (cur, at) = match &newer {
            Some((cur, line)) => (cur, *line),
            None => (an, "the working tree, not committed"),
        };
        let base = match repo.file_at(&commit.rev) {
            Ok(path) => base_program(&path.to_string_lossy(), opts),
            // The revision has no such file: the program begins after it.
            Err(crate::package::FetchError::Usage(_)) => break,
            Err(e) => return no_repo(e, layout, an.sources(), err),
        };
        let base = match base {
            Ok(base) => base,
            Err(NoBase::Unreadable(e)) => {
                let _ = writeln!(err, "{e}");
                return Exit::Refused;
            }
            Err(NoBase::Rejected(ds, _)) => {
                let _ = writeln!(
                    err,
                    "weir: `{item}` has had this interface since {at}; the program at {} has {} diagnostics under this weir, so its history is not read further",
                    commit.line,
                    ds.len()
                );
                return Exit::Diagnostics;
            }
        };
        let moved = crate::capdiff::of_item(&base, cur, &which).expect("both are checked");
        if let Some(m) = moved.filter(|m| m.class != crate::capdiff::Class::Body) {
            let _ = writeln!(out, "{m}\nin {at}");
            return Exit::Ok;
        }
        newer = Some((base, &commit.line));
    }
    // No older state has the item with another interface: the last one read added it.
    let (cur, at) = match &newer {
        Some((cur, line)) => (cur, *line),
        None if history.is_empty() => {
            let _ = writeln!(err, "weir: no commit has changed a file of {entry}");
            return Exit::Refused;
        }
        None => (an, "the working tree, not committed"),
    };
    let added = crate::capdiff::added(cur, &which).expect("the item is in every state read");
    let _ = writeln!(out, "{added}\nin {at}");
    Exit::Ok
}

/// What `weir build` reports beside what it builds: every item's instance count
/// (`--instances`) and what each instance costs (`--cost-report`).
#[derive(Clone, Copy)]
struct Reports<'a> {
    instances: bool,
    cost: Option<CostFormat>,
    load: Option<&'a checks::Key>,
}

/// `weir build --emit-llvm`: the program's LLVM IR, to `path` or `out`; the cost report, when
/// asked, to `out`, which then holds no IR (an `-o` is required for both, `main.rs`).
fn emit(
    prog: &Index<'_>,
    opts: BuildOpts<'_>,
    reports: Reports<'_>,
    path: Option<&str>,
    sources: &SourceMap,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use checks::build::{Entry, Product};
    let entry = opts.artifact(reports.load, reports.instances, Product::Llvm);
    let mut write_ir = |ir: &[u8], notes: &[u8]| {
        let _ = err.write_all(notes);
        if let Some(p) = path {
            if let Err(e) = std::fs::write(p, ir) {
                let _ = writeln!(err, "{p}: {e}");
                return Exit::Toolchain;
            }
        } else {
            let _ = out.write_all(ir);
        }
        Exit::Ok
    };
    if let Some((ir, notes)) = entry.as_ref().and_then(Entry::get) {
        return write_ir(&ir, &notes);
    }
    let emit = EmitOpts::for_build(
        opts,
        sources,
        crate::native::Isa::default(),
        opts.locations(sources),
    );
    let e = match crate::native::emit_llvm(prog, emit) {
        Ok(e) => e,
        Err(reason) => return toolchain(BuildError::OutsideSlice(reason), sources, err),
    };
    let mut notes = Vec::new();
    report_demoted(&e.demoted, sources, &mut notes);
    report_instances(&e.instances, reports.instances, &mut notes);
    report_confine(opts, e.authority, &mut notes);
    let status = write_ir(e.ir.as_bytes(), &notes);
    if status != Exit::Ok {
        return status;
    }
    if let Some(entry) = entry {
        entry.keep(e.ir.into_bytes(), &notes);
    }
    report_cost(e.cost.as_ref(), reports.cost, out);
    Exit::Ok
}

/// `--cost-report`'s report on `out`, as text or JSON.
fn report_cost(
    report: Option<&crate::native::cost::Report>,
    form: Option<CostFormat>,
    out: &mut dyn Write,
) {
    match (report, form) {
        (Some(r), Some(CostFormat::Text)) => drop(write!(out, "{}", r.text())),
        (Some(r), Some(CostFormat::Json)) => drop(writeln!(out, "{}", r.json())),
        _ => {}
    }
}

/// `weir build`: the native binary at `path`, `a.out` by default, its manifest at the path
/// `manifest` names (`--manifest`, systems.md §26.7) and its cost report on `out`.
fn build(
    prog: &Index<'_>,
    opts: BuildOpts<'_>,
    reports: Reports<'_>,
    path: Option<&str>,
    manifest: Option<(&str, &About<'_>)>,
    sources: &SourceMap,
    (out, err): (&mut dyn Write, &mut dyn Write),
) -> Exit {
    let path = std::path::Path::new(path.unwrap_or("a.out"));
    let job = match crate::native::Build::new(opts) {
        Ok(job) => job,
        Err(e) => return toolchain(e, sources, err),
    };
    let entry = job.entry(reports.load, reports.instances);
    if let Some((keys, notes)) = entry.as_ref().and_then(checks::build::Entry::get) {
        match job.relink(&keys, path) {
            Ok(Some(log)) => {
                let _ = err.write_all(log.as_bytes());
                let _ = err.write_all(&notes);
                return Exit::Ok;
            }
            Ok(None) => {}
            Err(e) => return toolchain(e, sources, err),
        }
    }
    match job.build(prog, sources, path) {
        Ok((built, keys)) => {
            // Remarks name Weir lines; clang's warnings name what it ignored.
            let _ = write!(err, "{}", built.clang);
            let mut notes = Vec::new();
            for p in &built.pars {
                if let Some(h) = &p.blocker {
                    let loc = sources.loc(p.span);
                    let _ = writeln!(
                        notes,
                        "note: par at {}:{} runs on one thread: {h} is driven from several branches",
                        loc.line, loc.col
                    );
                }
            }
            report_demoted(&built.demoted, sources, &mut notes);
            report_instances(&built.instances, reports.instances, &mut notes);
            report_confine(opts, built.authority, &mut notes);
            let _ = err.write_all(&notes);
            if let (Some(entry), Some(keys)) = (entry, keys) {
                entry.keep(keys, &notes);
            }
            report_cost(built.cost.as_ref(), reports.cost, out);
            let Some((at, about)) = manifest else {
                return Exit::Ok;
            };
            let text = crate::native::manifest::text(prog, about, opts, &built);
            match std::fs::write(at, text) {
                Ok(()) => Exit::Ok,
                Err(e) => {
                    let _ = writeln!(err, "{at}: {e}");
                    Exit::Toolchain
                }
            }
        }
        Err(e) => toolchain(e, sources, err),
    }
}

/// How many demotion notes a build prints before it counts the rest.
const DEMOTED_NOTES: usize = 10;

/// The `#[inline(always)]` budget's notes (`native::budget`), one a demoted function or clause
/// for the first `DEMOTED_NOTES`, then how many more: where it is declared and why, with the
/// function past the budget and both numbers. A build demoting nothing says nothing.
fn report_demoted(
    demoted: &[crate::native::budget::Demoted],
    sources: &SourceMap,
    err: &mut dyn Write,
) {
    use crate::native::budget::{BUDGET, Named, Reason};
    let site = |at: crate::syntax::Span| {
        let (file, loc, _) = sources.range(at);
        format!("{}:{}", sources.name(file), loc.line)
    };
    let name = |n: &Named| match n.at {
        Some(at) => format!("`{}` ({})", n.item, site(at)),
        None => n.item.clone(),
    };
    for d in demoted.iter().take(DEMOTED_NOTES) {
        let why = match &d.why {
            Reason::Recursion { through } => format!(
                "it calls {}, which reaches it again, and LLVM inlines a recursion of `always` functions around without end",
                name(through)
            ),
            Reason::Function { into, adds, total } => format!(
                "inlined at every call it would add {adds} lowered statements to {}, whose `always` callees add {total}, past the budget of {}",
                name(into),
                BUDGET.function
            ),
            Reason::Program { adds, total } => format!(
                "inlined at every call it would add {adds} lowered statements over the program, whose `always` functions add {total}, past the program's budget of {}",
                BUDGET.program
            ),
        };
        let _ = writeln!(
            err,
            "note: `{}` at {} is inlined as #[inline], not #[inline(always)]: {why}",
            d.item,
            site(d.at)
        );
    }
    if let Some(more) = demoted.len().checked_sub(DEMOTED_NOTES).filter(|&n| n > 0) {
        let _ = writeln!(
            err,
            "note: and {more} more functions are inlined as #[inline], not #[inline(always)]"
        );
    }
}

/// `--confine`'s note: the root authority the binary keeps and the classes its kernel refuses
/// (systems.md §26), so the policy a reviewer reads is the one the build computed.
fn report_confine(
    opts: BuildOpts<'_>,
    authority: crate::native::confine::Authority,
    err: &mut dyn Write,
) {
    if opts.confine {
        let _ = writeln!(err, "note: --confine: the program {authority}");
    }
}

/// Monomorphisation cost (design §10.2): an item specialised past `INSTANCE_NOTE` under one
/// choice of its type arguments gets a note naming that count and the escape, a `dyn` parameter
/// (R-Dyn); `all` prints every item's whole count.
fn report_instances(instances: &[InstanceCount], all: bool, err: &mut dyn Write) {
    for InstanceCount {
        item,
        total,
        per_types,
    } in instances
    {
        if all {
            let _ = writeln!(err, "instances: `{item}` {total}");
        } else if *per_types > crate::native::INSTANCE_NOTE {
            let of = if per_types == total {
                String::new()
            } else {
                format!(" under one choice of its type arguments ({total} over all)")
            };
            let _ = writeln!(
                err,
                "note: `{item}` has {per_types} native instances{of}, one per closure literal and handler tuple it is specialised to: a `Box<dyn Fn …>` parameter (`Box[r] dyn fn …`) makes it one"
            );
        }
    }
}

/// What `weir fmt` does with the canonical text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FmtMode {
    /// Print it.
    Print,
    /// Compare it with the file: exit 0 when equal, else 6 with the first differing line.
    Check,
    /// Rewrite the file in place.
    Write,
}

/// What `weir explain` prints.
pub enum Explain {
    /// The statement of the rule of that name, then its example.
    Rule(String),
    /// Every stated rule's name and first sentence.
    List,
}

/// `weir explain <rule>|--list`: the rule's statement as the specification gives it
/// (`rules::statement`) and, after a blank line, a program it rejects with what `weir check`
/// prints for it (`rules::example`), or a line per rule; exit 2 naming `--list` when no rule
/// has the name.
pub fn explain(what: &Explain, out: &mut dyn Write, err: &mut dyn Write) -> Exit {
    match what {
        Explain::List => {
            for s in crate::rules::statements() {
                let first = s.summary.split_inclusive(". ").next().unwrap_or(s.summary);
                let _ = writeln!(out, "{:<18} {}", s.name, first.trim_end());
            }
            Exit::Ok
        }
        Explain::Rule(name) => match crate::rules::statement(name) {
            Some(s) => {
                let _ = write!(out, "{s}");
                if let Some(e) = crate::rules::example(name) {
                    let _ = write!(out, "\n{e}");
                }
                Exit::Ok
            }
            None => {
                let _ = writeln!(
                    err,
                    "weir: no rule `{name}`: a diagnostic names its rule in `error[…]`, and `weir explain --list` prints every rule"
                );
                Exit::Refused
            }
        },
    }
}

/// `weir bind` (research/ffi.md §4.4): with `--sym` and `--const`, each symbol's raw-layer
/// declaration (with `--row`, an authority extern's) and each constant's `const`, read from
/// the headers through clang; with `--check <file>`, each linked extern of the program's own
/// files against the headers by ABI class. Exit 1 when a symbol or constant does not map or an
/// extern does not match, 2 when the file cannot be read or does not parse or elaborate (its
/// diagnostics in `layout`), 7 when clang fails.
pub fn bind(
    req: &crate::bind::Request,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use crate::bind::{Header, Mode};
    // The program is read first: a file that cannot be read or parsed needs no clang.
    let an = match &req.mode {
        Mode::Write(_) => None,
        Mode::Check(path) => {
            let src = match std::fs::read_to_string(path) {
                Ok(src) => src,
                Err(e) => {
                    let _ = writeln!(err, "{path}: {e}");
                    return Exit::Refused;
                }
            };
            let opts = Command::Elaborate.load_options(true);
            let an = Analysis::load(path, &src, &crate::package::FsLoader, opts);
            if an.program().is_err() {
                print(
                    &diagnostics::collect(&an, Scope::Elaboration),
                    layout,
                    an.sources(),
                    err,
                );
                return Exit::Refused;
            }
            Some(an)
        }
    };
    let header = match Header::read(req) {
        Ok(h) => h,
        Err(e) => {
            let _ = writeln!(err, "weir: bind: {e}");
            return Exit::Toolchain;
        }
    };
    let all = match (&req.mode, &an) {
        (Mode::Write(layer), _) => crate::bind::generate(&header, req, layer, out, err),
        (Mode::Check(_), Some(an)) => {
            let prog = an.program().expect("elaborated above");
            crate::bind::check(&header, prog, an.sources(), out)
        }
        (Mode::Check(_), None) => unreachable!("loaded above"),
    };
    any(!all)
}

/// `weir fetch [--locked] [<dir>]` (decision 4101): fetches the git dependencies of the
/// package at or above `dir` and writes its `weir.lock`, printing a line per git package and
/// `wrote <lockfile>` when it changed. Exit 1 when the dependency graph breaks a rule, 2 when
/// there is no package or a manifest is invalid, 6 when `--locked` and the lockfile does not
/// pin the graph, 7 when git fails or a fetched tree cannot be trusted. The graph's
/// diagnostics print in `layout`.
pub fn fetch(
    dir: &std::path::Path,
    mode: crate::package::FetchMode,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use crate::package::FetchError;
    match crate::package::fetch(dir, mode) {
        Ok(done) => {
            for l in &done.lines {
                let _ = writeln!(out, "{l}");
            }
            if let Some(path) = done.wrote {
                let _ = writeln!(out, "wrote {}", path.display());
            }
            Exit::Ok
        }
        Err(FetchError::Graph(ds)) => {
            print(&ds, layout, &SourceMap::default(), err);
            Exit::Diagnostics
        }
        Err(FetchError::Usage(msg)) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Refused
        }
        Err(FetchError::Locked(msg)) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Differs
        }
        Err(FetchError::Tool(msg)) => {
            let _ = writeln!(err, "weir: {msg}");
            Exit::Toolchain
        }
    }
}

/// `weir fmt --check | --write` over `paths` (surface.md §14): each named file, and every
/// `.weir` file beneath each named directory, in path order. Every file is formatted whatever
/// an earlier one did, and the exit is the first of 2 (a path that cannot be read or written,
/// a named file that is no `.weir`), 1 (`S-Parse`) and 6 (`--check`, not canonical) that any
/// file gave; a file's errors print in `layout`.
pub fn fmt_paths(
    paths: &[String],
    mode: FmtMode,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use std::path::{Path, PathBuf};
    /// Every `.weir` file beneath `dir`, as `weir test <dir>` finds a package's modules but in
    /// every directory that is not hidden or `target`; a symlink is never followed, so no file
    /// outside `dir` is reached. `false` when a directory could not be listed, which `err` names.
    fn walk(dir: &Path, files: &mut Vec<PathBuf>, err: &mut dyn Write) -> bool {
        let entries = std::fs::read_dir(dir).and_then(|entries| {
            let entry = |e: std::io::Result<std::fs::DirEntry>| {
                let e = e?;
                Ok((e.file_name(), e.path(), e.file_type()?))
            };
            entries.map(entry).collect::<std::io::Result<Vec<_>>>()
        });
        let entries = match entries {
            Ok(entries) => entries,
            Err(e) => {
                let _ = writeln!(err, "{}: {e}", dir.display());
                return false;
            }
        };
        let mut listed = true;
        for (name, path, kind) in entries {
            let name = name.to_string_lossy();
            if kind.is_dir() {
                if !name.starts_with('.') && name != "target" {
                    listed &= walk(&path, files, err);
                }
            } else if kind.is_file() && name.ends_with(".weir") {
                files.push(path);
            }
        }
        listed
    }
    let mut worst = Exit::Ok;
    for named in paths {
        let mut files = Vec::new();
        if Path::new(named).is_dir() {
            if !walk(Path::new(named), &mut files, err) {
                worst = Exit::Refused;
            }
            files.sort();
        } else {
            files.push(PathBuf::from(named));
        }
        for file in files {
            let path = file.to_string_lossy();
            let end = match std::fs::read_to_string(&file) {
                Ok(src) => fmt(&path, &src, mode, layout, out, err),
                Err(e) => {
                    let _ = writeln!(err, "{path}: {e}");
                    Exit::Refused
                }
            };
            // The codes in the order they win.
            worst = [Exit::Refused, Exit::Diagnostics, Exit::Differs]
                .into_iter()
                .find(|e| [worst, end].contains(e))
                .unwrap_or(Exit::Ok);
        }
    }
    worst
}

/// `weir fmt [--check | --write] <path>` on the file's text `src` (surface.md §14); `--write`
/// prints `wrote <path>` for a file it rewrote, and a file that does not parse its errors in
/// `layout`.
pub fn fmt(
    path: &str,
    src: &str,
    mode: FmtMode,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use crate::surface::format;
    if !path.ends_with(".weir") {
        let _ = writeln!(
            err,
            "weir fmt: {path}: only surface `.weir` files have a formatter (`.w` has none)"
        );
        return Exit::Refused;
    }
    let text = match format::format(src) {
        Ok(text) => text,
        Err(e) => {
            let mut sm = SourceMap::default();
            sm.add_surface(FileId::ENTRY, path, src);
            print(
                &diagnostics::surface_errors(&sm, &e.errors),
                layout,
                &sm,
                err,
            );
            return Exit::Diagnostics;
        }
    };
    match mode {
        FmtMode::Print => {
            let _ = write!(out, "{text}");
            Exit::Ok
        }
        FmtMode::Check | FmtMode::Write if text == src => Exit::Ok,
        // The file against its canonical layout as a unified diff on stdout.
        FmtMode::Check => {
            let formatted = format!("{path} (formatted)");
            if let Some(diff) = format::diff(path, &formatted, src, &text) {
                let _ = write!(out, "{diff}");
            }
            let _ = writeln!(err, "{path}: not formatted");
            Exit::Differs
        }
        // Through a symlink to the file it names, as an editor saves; renamed into place, so a
        // failed write leaves the source whole.
        FmtMode::Write => {
            let target = std::fs::canonicalize(path).unwrap_or_else(|_| path.into());
            match crate::package::replace(&target, &text) {
                Ok(()) => {
                    let _ = writeln!(out, "wrote {path}");
                    Exit::Ok
                }
                Err(e) => {
                    let _ = writeln!(err, "{e}");
                    Exit::Refused
                }
            }
        }
    }
}

/// `weir doc [--out <dir>] [--std | <file.weir> | <dir>]` (surface.md §15): the API reference of
/// `target`, its pages in Markdown and HTML written into `dir`, or without one the Markdown
/// pages on stdout. Exit 1 when the modules do not parse or elaborate (their diagnostics in
/// `layout`), 2 for no package or an unreadable file, 7 when `dir` cannot be written.
pub fn doc(
    target: &crate::doc::Target,
    dir: Option<&std::path::Path>,
    loader: &dyn crate::surface::Loader,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    use crate::doc::{self, Refusal};
    let r = doc::load(target, loader, layout)
        .and_then(|(an, files)| doc::reference(&an, target, &files, layout));
    let r = match r {
        Ok(r) => r,
        Err(Refusal::Usage(msg)) => {
            let _ = writeln!(err, "weir: {msg}");
            return Exit::Refused;
        }
        Err(Refusal::Diagnostics(text)) => {
            let _ = write!(err, "{text}");
            return Exit::Diagnostics;
        }
    };
    let Some(dir) = dir else {
        let _ = write!(out, "{}", doc::markdown::concatenated(&r));
        return Exit::Ok;
    };
    let site = |r: &doc::Reference| {
        doc::markdown::pages(r)
            .into_iter()
            .chain(doc::html::pages(r))
    };
    let pages: Vec<(String, String)> = site(&r).collect();
    // std's pages, which the reference's links into std reach, go in a subdirectory.
    let std_pages: Vec<(String, String)> = (r.std.iter()).flat_map(|s| site(s)).collect();
    let std_dir = dir.join(doc::STD_DIR);
    let written = doc::write(dir, &pages).and_then(|()| match std_pages.is_empty() {
        true => Ok(()),
        false => doc::write(&std_dir, &std_pages),
    });
    match written {
        Ok(()) => {
            let _ = write!(out, "wrote {} files to {}", pages.len(), dir.display());
            if !std_pages.is_empty() {
                let _ = write!(out, ", and std's reference to {}", std_dir.display());
            }
            let _ = writeln!(out);
            Exit::Ok
        }
        Err(e) => {
            let _ = writeln!(err, "weir: {}: {e}", dir.display());
            Exit::Toolchain
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::INTERFACE_RENDERS;

    /// `weir check` of a program in no package reads no interface, so it renders none, std's
    /// included: a report's are rendered on first use (`Report::interfaces`), once.
    #[test]
    fn check_outside_a_package_renders_no_interface() {
        let renders = || INTERFACE_RENDERS.with(|n| n.get());
        let check = Command::Check { explain: None };
        let opts = check.load_options(false);
        let an = Analysis::load("t.weir", "fn main() {}\n", &crate::surface::NoFiles, opts);
        let before = renders();
        let p = printed(&an, &Packages::default(), &check, Layout::Human);
        assert_eq!((p.exit, p.text.as_str()), (Exit::Ok, "ok\n"));
        assert_eq!(renders(), before, "`weir check` rendered interfaces");
        let first = an.interfaces().expect("parses").len();
        assert!(first > 0);
        assert_eq!(an.interfaces().expect("parses").len(), first);
        assert_eq!(renders(), before + 1);
    }

    /// The threads a command runs on, which decide `main`'s allocator tuning: an exploration's
    /// jobs, one for every other command.
    #[test]
    fn a_command_runs_on_its_explorations_jobs() {
        let budget = ExploreBudget {
            jobs: 4,
            ..ExploreBudget::paths(1)
        };
        let test = |runner| Command::Test {
            runner,
            budget,
            limits: Limits::DEFAULT,
            coins: Vec::new(),
            filter: Vec::new(),
        };
        assert_eq!(test(TestRunner::Explore).threads(), 4);
        assert_eq!(test(TestRunner::Run).threads(), 1);
        assert_eq!(Command::Check { explain: None }.threads(), 1);
    }
}
