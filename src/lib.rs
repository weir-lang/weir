//! Weir: surface language, Core W checker, reference interpreter, native backend, std and tools.
// What std panics on in the playground's wasm engine (clippy.toml): the library calls it only
// where the engine never goes, under an `#[expect]` saying why. Its unit tests run natively.
#![cfg_attr(not(test), warn(clippy::disallowed_methods))]

/// An enum of named things (rules, monitors, built-in families) with `ALL`, `name` and
/// `from_name` generated from one table of variants and names, so a variant cannot be left out of
/// `ALL`, which the tests read to demand a witness case for each.
macro_rules! named_enum {
    ($(#[$m:meta])* $vis:vis enum $t:ident { $($(#[$vm:meta])* $v:ident => $name:literal,)* }) => {
        $(#[$m])*
        $vis enum $t {
            $($(#[$vm])* $v,)*
        }

        impl $t {
            pub const ALL: &[$t] = &[$($t::$v,)*];

            /// The name as written in the docs, diagnostics, programs and corpus annotations.
            pub const fn name(self) -> &'static str {
                match self {
                    $($t::$v => $name,)*
                }
            }

            /// The variant named `name`.
            pub fn from_name(name: &str) -> Option<$t> {
                Some(match name {
                    $($name => $t::$v,)*
                    _ => return None,
                })
            }
        }
    };
}

pub mod bind;
pub mod bound;
pub(crate) mod cache;
pub mod capdiff;
pub mod check;
pub mod cli;
pub mod coins;
pub mod comptime;
pub mod conform;
pub mod diagnostics;
pub mod doc;
pub mod exit;
pub mod float;
pub(crate) mod fxhash;
pub mod interp;
pub mod json;
pub(crate) mod kept;
pub mod kernel;
pub mod layout;
pub mod lsp;
pub mod native;
pub mod package;
pub mod por;
pub mod prelude;
pub mod print;
pub mod query;
pub mod rules;
pub mod runnable;
pub(crate) mod sha256;
pub mod stdlib;
pub mod surface;
pub mod syntax;

use std::borrow::Cow;
use std::fmt;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, TryLockError};
use std::time::Duration;

use check::{Explanation, Index, ItemInterface, Report, Watch};
use surface::{Elaboration, LoadOptions, Loader, SurfaceError};
use syntax::{FileId, ParseError, Program, Render, SourceMap, Span};

/// Stack of a thread that parses, checks and runs: every pass recurses on the tree, and
/// `syntax::MAX_NESTING` is sized to fit well inside this.
pub const STACK_BYTES: usize = 256 << 20;

/// How often a watched check waiting for another's (`Analysis::lock_seed`) reads its cancel.
const SEED_POLL: Duration = Duration::from_millis(5);

/// What a report of an internal error (a panic) adds: the fault is weir's, not the program's.
pub const BUG_NOTE: &str =
    "this is a weir bug: please report it with the program that triggered it";

/// The message a panic's `payload` carries (`panic!`'s formatted text), or a placeholder for a
/// payload of another type.
pub fn panic_message(payload: &(dyn std::any::Any + Send)) -> &str {
    match payload.downcast_ref::<&str>() {
        Some(s) => s,
        None => payload
            .downcast_ref::<String>()
            .map_or("(no message)", String::as_str),
    }
}

/// Why a program could not be parsed or elaborated into Core W.
#[derive(Debug)]
pub enum Failure {
    Parse(ParseError),
    Surface(Vec<SurfaceError>),
}

impl Failure {
    /// The first error's primary span.
    pub fn span(&self) -> Span {
        match self {
            Failure::Parse(e) => e.span,
            Failure::Surface(es) => es.first().map_or_default(|e| e.span),
        }
    }
}

impl Render for Failure {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Parse(e) => e.render(sm, f),
            Failure::Surface(es) => es.render(sm, f),
        }
    }
}

/// One program as every command sees it: its texts, its parse (the prelude, `FileId::Prelude`,
/// then the user file, `FileId::USER`) and the check of it, each computed once. `main.rs`, the
/// tests and a language server are its clients; none re-derives what it holds.
pub struct Analysis {
    sources: SourceMap,
    program: Result<Program, Failure>,
    /// Where the parse of a `.w` program read each user name (empty for a surface program).
    names: Vec<syntax::NameSite>,
    elaboration: Option<Elaboration>,
    /// Checked once, under the `seed` lock (`check`).
    report: OnceLock<Report>,
    /// The run-order graph of the check (`run_graph`), computed on first use.
    graph: OnceLock<conform::Graph>,
    /// What the first `report` reuses: `comptime`'s last check (of the reaches of the `const`s
    /// it evaluated), or the earlier analysis's (`reanalyse`). Dropped by the report that
    /// completes; a cancelled one leaves it for the next.
    seed: Mutex<Option<comptime::Seed>>,
    /// The navigation index of a `.w` program, built from its parse on first use (`nav`).
    core_nav: OnceLock<Arc<surface::nav::Nav>>,
    /// The `const` evaluations computed for the program (`comptime`) or kept from the earlier
    /// analysis, for `reanalyse`.
    comptime: Option<comptime::Record>,
    /// What of a rejected surface program is still checked (surface.md §1 "Errors of every
    /// phase"), and its check (`rest`), computed on first use.
    rest: Option<surface::Rest>,
    rest_report: OnceLock<(Program, Report)>,
    /// How the program was loaded, which `whole_std` loads it again with but for std.
    opts: LoadOptions,
    /// The whole-std analysis of the same text (`whole_std`), made on first use.
    whole: OnceLock<Box<Analysis>>,
    /// The key of the check a run of the program keeps (`load_kept`), `None` when it keeps none.
    key: Option<kept::Key>,
}

/// What an analysis leaves the next analysis of its edited program (`Analysis::reanalyse`): its
/// check, holding the program it checked, and the `const` evaluations it ran.
pub struct Earlier {
    reuse: Option<(comptime::Seed, comptime::Record)>,
    /// Whether the program was elaborated from a surface file: its edit is too.
    surface: bool,
    /// The base of std's lowering the program was lowered over, alive until its edit is
    /// lowered over it too.
    base: Option<surface::lower::KeptBase>,
}

/// Why there is no analysis of a loaded program (`Analysis::analysed`).
enum Undone {
    Cancelled(Earlier),
    /// Its `const`s run bodies its load left out (`comptime::Unevaluated::Headers`): it is to be
    /// loaded with `whole`. What a later evaluation may reuse.
    Headers(Option<(comptime::Seed, comptime::Record)>),
}

/// `opts`, every std body loaded.
fn whole(opts: LoadOptions) -> LoadOptions {
    LoadOptions {
        headers: false,
        imports: false,
        ..opts
    }
}

impl Earlier {
    /// The analysis of `src`, the user file edited (shown as `path`, loaded as the analysis this
    /// came from was, with `opts`), reusing every instance check and `const` value whose key is
    /// unchanged (`check::report`, `comptime::evaluate`): equal to a cold analysis in everything
    /// but its report's `rechecked` and `reused`. Its check runs on first use
    /// (`Analysis::report`). When `watch`'s cancel becomes true while it waits for std's base
    /// or during its `const` evaluation's checks, `Err` is what a later analysis may reuse
    /// instead.
    pub fn reanalyse(
        self,
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        watch: Option<Watch<'_>>,
    ) -> Result<Analysis, Earlier> {
        let kept = surface::StdLowering::Kept;
        let Earlier {
            reuse,
            surface: elaborated,
            base,
        } = self;
        let an = match elaborated {
            true => Analysis::new_surface_with(path, src, loader, opts, reuse, watch, kept),
            false => Analysis::new_with(path, src, Some(loader), opts, reuse, watch),
        };
        // A cancelled edit keeps its program's base for the next.
        an.map_err(|later| Earlier {
            base: later.base.or(base),
            ..later
        })
    }
}

impl Analysis {
    /// Parses the prelude and `src`, shown in diagnostics as `path`.
    pub fn new(path: &str, src: &str) -> Analysis {
        Analysis::new_with(path, src, None, LoadOptions::default(), None, None)
            .unwrap_or_else(|_| unreachable!("uncancellable"))
    }

    /// `new`, reusing `prev`'s checks and values where their keys are unchanged (`analysed`).
    fn new_with(
        path: &str,
        src: &str,
        loader: Option<&dyn Loader>,
        opts: LoadOptions,
        prev: Option<(comptime::Seed, comptime::Record)>,
        watch: Option<Watch<'_>>,
    ) -> Result<Analysis, Earlier> {
        let mut sources = SourceMap::default();
        let (program, names) = match Analysis::parse_core(&mut sources, path, src, loader, opts) {
            Ok((prog, names)) => (Ok(prog), names),
            Err(e) => (Err(e), Vec::new()),
        };
        match Analysis::analysed(sources, program, names, None, opts, prev, watch) {
            Ok(an) => Ok(an),
            Err(Undone::Cancelled(earlier)) => Err(earlier),
            Err(Undone::Headers(prev)) => {
                Analysis::new_with(path, src, loader, whole(opts), prev, watch)
            }
        }
    }

    /// The Core W file `src` at `path` parsed beside the prelude and the std modules its `use`
    /// lines load (syntax.md "Modules"), with the names the parse read.
    fn parse_core(
        sources: &mut SourceMap,
        path: &str,
        src: &str,
        loader: Option<&dyn Loader>,
        opts: LoadOptions,
    ) -> Result<(Program, Vec<syntax::NameSite>), Failure> {
        let ld: &dyn Loader = loader.unwrap_or(&surface::NoFiles);
        // A parse error in the `use` lines is the whole file's parse's to report.
        let mut uses = syntax::parse_uses(FileId::USER, src).unwrap_or_default();
        let (mut prog, mut committed) = if uses.is_empty() {
            (surface::parse_prelude(sources), Vec::new())
        } else {
            let ld = package::Std(ld);
            match surface::elaborate_uses(path, &mut uses, &ld, sources, opts.headers) {
                Ok(p) => p,
                Err(errs) => {
                    // The errors are at the `use` lines, which render from the file's text.
                    sources.add_module(FileId::USER, path, src);
                    return Err(Failure::Surface(errs));
                }
            }
        };
        let imported: Vec<(String, Span)> = (uses.iter().flat_map(|u| &u.items))
            .map(|i| (i.name.clone(), i.span))
            .collect();
        // A name an import binds names nothing else: a built-in, a prelude item, or (below) an
        // item of the file.
        let taken = |n: &str| {
            syntax::Builtin::from_name(n).is_some()
                || (prog.items()).any(|i| i.name() == Some(n) && i.span().file == FileId::Prelude)
        };
        if let Some((n, at)) = imported.iter().find(|(n, _)| taken(n)) {
            sources.add_module(FileId::USER, path, src);
            let msg = format!("`{n}` is imported here but also names a built-in or prelude item");
            let e = syntax::ParseError {
                span: *at,
                msg,
                fix: None,
            };
            return Err(Failure::Parse(e));
        }
        let cores: std::collections::HashMap<String, String> = (uses.iter().flat_map(|u| &u.items))
            .map(|i| (i.core.clone(), i.name.clone()))
            .collect();
        let names = syntax::parse_core_into(&mut prog, sources, FileId::USER, path, src, uses)
            .map_err(Failure::Parse)?;
        let mine = (prog.items())
            .filter(|i| i.span().file == FileId::USER)
            .find_map(|i| Some((i.name().filter(|d| cores.contains_key(*d))?, i.span())));
        if let Some((core, span)) = mine {
            let n = &cores[core];
            let msg = format!("`{n}` is declared here but also imported by a `use` line");
            let e = syntax::ParseError {
                span,
                msg,
                fix: None,
            };
            return Err(Failure::Parse(e));
        }
        syntax::fill_homes(&mut prog);
        if let Some(loader) = loader {
            // A Core W file in a package declares its `pub fn`s by its `.iface` too.
            let mut files = [surface::SourceFile {
                id: FileId::USER,
                name: path.to_string(),
                module: Vec::new(),
                uses: Default::default(),
                rooted: Vec::new(),
                deps: Vec::new(),
                package: false,
                header: false,
                imported: Span {
                    file: FileId::USER,
                    item: syntax::ItemId::FILE,
                    lo: 0,
                    hi: 0,
                },
                // A Core W file's gate is the package pass's (`package::Packages`).
                unsafe_denied: None,
            }];
            let dir = std::path::Path::new(path)
                .parent()
                .unwrap_or(std::path::Path::new(""));
            let root = loader.package(dir).map(|p| p.root);
            let opts = whole(opts);
            committed.extend(surface::committed_interfaces(
                &mut files,
                std::slice::from_ref(&root),
                root.as_deref(),
                loader,
                opts,
            ));
        }
        if loader.is_some() || !committed.is_empty() {
            prog.interfaces = surface::declare(&prog, sources, &committed);
            prog.interfaces.lib = opts.library;
        }
        Ok((prog, names))
    }

    /// The analysis of `program`, parsed or elaborated into `sources`. One that declares `const`s
    /// is evaluated (`comptime`), taking `prev` to reuse its checks and values where their keys
    /// are unchanged, and its `report` reuses the checks evaluation ran; any other keeps `prev`
    /// for its `report`, or for the next analysis if it did not parse. `Err` is why there is
    /// none.
    fn analysed(
        sources: SourceMap,
        program: Result<Program, Failure>,
        names: Vec<syntax::NameSite>,
        elaboration: Option<Elaboration>,
        opts: LoadOptions,
        prev: Option<(comptime::Seed, comptime::Record)>,
        watch: Option<Watch<'_>>,
    ) -> Result<Analysis, Undone> {
        let surface = elaboration.is_some();
        let (program, seed, comptime) = match program {
            Ok(first) if !first.consts.is_empty() => match comptime::evaluate(first, prev, watch) {
                Ok(e) => (Ok(e.program), e.seed, Some(e.record)),
                Err(comptime::Unevaluated::Headers(prev)) => return Err(Undone::Headers(prev)),
                Err(comptime::Unevaluated::Cancelled(reuse)) => {
                    let base = elaboration.and_then(|e| e.base);
                    return Err(Undone::Cancelled(Earlier {
                        reuse,
                        surface,
                        base,
                    }));
                }
            },
            program => {
                let (seed, record) = prev.unzip();
                (program, seed, record)
            }
        };
        Ok(Analysis {
            sources,
            program,
            names,
            elaboration,
            report: OnceLock::new(),
            graph: OnceLock::new(),
            seed: Mutex::new(seed),
            core_nav: OnceLock::new(),
            comptime,
            rest: None,
            rest_report: OnceLock::new(),
            opts,
            whole: OnceLock::new(),
            key: None,
        })
    }

    /// Elaborates and parses the surface program at `path` with text `src`, loading modules
    /// through `loader`, with the default options.
    pub fn new_surface(path: &str, src: &str, loader: &dyn Loader) -> Analysis {
        let (opts, kept) = (LoadOptions::default(), surface::StdLowering::Kept);
        Analysis::new_surface_with(path, src, loader, opts, None, None, kept)
            .unwrap_or_else(|_| unreachable!("uncancellable"))
    }

    /// `new_surface`, reusing `prev` as `new_with` does, std's modules lowered as `lowering`
    /// says; `Err` also when `watch`'s cancel becomes true while it waits for std's base.
    fn new_surface_with(
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        prev: Option<(comptime::Seed, comptime::Record)>,
        watch: Option<Watch<'_>>,
        lowering: surface::StdLowering,
    ) -> Result<Analysis, Earlier> {
        let mut sources = SourceMap::default();
        let std = package::Std(loader);
        let how = (lowering, watch.map(|w| w.cancel));
        let (elab, prog) = match surface::elaborate_with(path, src, &std, &mut sources, opts, how) {
            Ok(elaborated) => elaborated,
            Err(building) => {
                return Err(Earlier {
                    reuse: prev,
                    surface: true,
                    base: Some(building),
                });
            }
        };
        let (prog, rest) = match prog {
            Ok(prog) => (Ok(prog), None),
            Err(r) => (Err(Failure::Surface(r.errors)), r.rest),
        };
        // What is left of a rejected program is evaluated once asked for (`rest`), when nothing
        // loads.
        let left = (rest.as_ref()).is_some_and(|r| comptime::needs_bodies(&r.program));
        let analysed = match left && opts.headers {
            true => Err(Undone::Headers(prev)),
            false => Analysis::analysed(sources, prog, Vec::new(), Some(elab), opts, prev, watch),
        };
        match analysed {
            Ok(mut an) => {
                an.rest = rest;
                Ok(an)
            }
            Err(Undone::Cancelled(earlier)) => Err(earlier),
            Err(Undone::Headers(prev)) => {
                let opts = whole(opts);
                Analysis::new_surface_with(path, src, loader, opts, prev, watch, lowering)
            }
        }
    }

    /// The program at `path`: a surface one for a `.weir` path, else a Core W one.
    pub fn load(path: &str, src: &str, loader: &dyn Loader, opts: LoadOptions) -> Analysis {
        Analysis::load_watched(path, src, loader, opts, None)
            .unwrap_or_else(|_| unreachable!("uncancellable"))
    }

    /// `load`, keyed to keep its check for a later run by this binary (`kept`, `keep`) unless
    /// the cache is off (docs/commands.md `WEIR_CHECK_CACHE`).
    pub fn load_kept(path: &str, src: &str, loader: &dyn Loader, opts: LoadOptions) -> Analysis {
        Analysis::load_keyed(path, src, loader, opts, |read| read.key(path, src, opts))
    }

    /// `load_kept` with the kept checks in directory `dir`, not the per-user cache.
    #[doc(hidden)]
    pub fn load_kept_in(
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        dir: std::path::PathBuf,
    ) -> Analysis {
        let key = |read: kept::Recorder| read.key_in(dir, path, src, opts);
        Analysis::load_keyed(path, src, loader, opts, key)
    }

    /// `load` through a recorder of what the load reads, which `key` turns into the key.
    fn load_keyed(
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        key: impl FnOnce(kept::Recorder) -> Option<kept::Key>,
    ) -> Analysis {
        let read = kept::Recorder::new(loader);
        let mut an = Analysis::load(path, src, &read, opts);
        an.key = key(read);
        an
    }

    /// The index a checked run reads, from the check this binary kept of the program
    /// (`load_kept`), which reported nothing: `accepted()`'s without the check, which a build
    /// with debug assertions runs aside (leaving `checked` false) and compares.
    pub fn kept(&self) -> Option<Index<'_>> {
        let prog = self.program().ok()?;
        let lits = kept::kept(self.key.as_ref()?)?;
        if cfg!(debug_assertions) {
            let mut r = check::report(prog, None, None).expect("uncancellable");
            if let Some(facts) = kept::embedded(prog, self.opts) {
                r.include_embedded(facts);
            }
            let same = r.diags.is_empty() && check::run_facts(&r.literals) == lits;
            assert!(same, "the kept check differs from the program's check");
        }
        Some(Index::new(prog).with_literals(Cow::Owned(lits)))
    }

    /// The key of the program's whole load (`load_kept`), `None` when it keeps no check: what a
    /// kept test's printed report is read back under (`kept::outcomes`).
    pub(crate) fn kept_key(&self) -> Option<&kept::Key> {
        self.key.as_ref()
    }

    /// Whether this analysis has run its check (`report`), which a run from a kept check never
    /// asks for.
    pub fn checked(&self) -> bool {
        self.report.get().is_some()
    }

    /// Keeps the program's check for a later run (`kept`): to be called once nothing is
    /// reported of it (`diagnostics::reported`), when it was loaded to keep it.
    pub fn keep(&self) {
        if let (Some(key), Ok(r)) = (&self.key, self.report()) {
            kept::keep(key, &r.literals);
        }
    }

    /// `load` of a surface program, std's modules lowered first in its own environment
    /// (`surface::StdLowering::First`): what tests/std_base.rs compares a lowering over std's
    /// base with.
    #[doc(hidden)]
    pub fn load_std_first(
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
    ) -> Analysis {
        let first = surface::StdLowering::First;
        Analysis::new_surface_with(path, src, loader, opts, None, None, first)
            .unwrap_or_else(|_| unreachable!("uncancellable"))
    }

    /// `load`, cancelled when `watch`'s cancel becomes true while it waits for std's base or
    /// during its `const` evaluation's checks (`comptime`); `Err` is then what a later analysis
    /// may reuse.
    pub fn load_watched(
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        watch: Option<Watch<'_>>,
    ) -> Result<Analysis, Earlier> {
        if path.ends_with(".weir") {
            let kept = surface::StdLowering::Kept;
            Analysis::new_surface_with(path, src, loader, opts, None, watch, kept)
        } else {
            Analysis::new_with(path, src, Some(loader), opts, None, watch)
        }
    }

    /// The texts and item anchors that render every span of the program, its parse error and
    /// its check.
    pub fn sources(&self) -> &SourceMap {
        &self.sources
    }

    /// `text`, written at `at` in the program, as its messages show it: its Core W item names
    /// read as the program's author writes them (`syntax::rename`).
    pub(crate) fn shown(&self, at: Span, text: &str) -> String {
        syntax::rename(&self.sources, at, text).into_owned()
    }

    /// Shows the entry file as `name` in every message from now on, wherever it was loaded from:
    /// a doc test's program (`doc::doctest`) is shown as the file a reader would save it to.
    pub fn show_entry_as(&mut self, name: &str) {
        let entry = self.entry_file();
        self.sources.rename(entry, name);
    }

    /// Shows every file under the entry's directory by its path from there, as `weir run` of
    /// the entry run in that directory shows it: a doc test's output (`doc::doctest`), which its
    /// footer pins, is then the same wherever `weir test` runs.
    pub fn show_files_from_entry_dir(&mut self) {
        let entry = std::path::Path::new(self.sources.name(self.entry_file()));
        let Some(dir) = entry.parent().filter(|d| !d.as_os_str().is_empty()) else {
            return;
        };
        let shown: Vec<(FileId, String)> = (self.sources.files())
            .filter_map(|f| {
                let rest = std::path::Path::new(self.sources.name(f))
                    .strip_prefix(dir)
                    .ok()?;
                Some((f, rest.to_string_lossy().into_owned()))
            })
            .collect();
        for (f, name) in shown {
            self.sources.rename(f, &name);
        }
    }

    pub fn elaboration(&self) -> Option<&Elaboration> {
        self.elaboration.as_ref()
    }

    /// What a surface program calls its items and shows outside each module; `None` for a Core W
    /// one.
    pub fn surface_names(&self) -> Option<&surface::Names> {
        self.elaboration.as_ref()?.names.as_ref()
    }

    /// Whether the program's expressions have types an editor reads (`query::editor_type`): its
    /// program elaborated, or its lowering failed with what inference had settled
    /// (`Elaboration::partial`).
    pub fn typed(&self) -> bool {
        self.program.is_ok() || (self.elaboration.as_ref()).is_some_and(|e| !e.partial.is_empty())
    }

    /// The navigation index: the surface one for a `.weir` program (empty for a file that did
    /// not parse), the Core W one for a `.w` program (empty when its parse failed).
    pub fn nav(&self) -> &Arc<surface::nav::Nav> {
        match &self.elaboration {
            Some(e) => &e.nav,
            None => self.core_nav.get_or_init(|| match &self.program {
                Ok(prog) => Arc::new(surface::core_nav::core_nav(
                    prog,
                    &self.sources,
                    &self.names,
                )),
                Err(_) => Arc::default(),
            }),
        }
    }

    pub fn program(&self) -> Result<&Program, &Failure> {
        self.program.as_ref()
    }

    /// The parsed program, for clients that transform it.
    pub fn into_program(self) -> Result<Program, Failure> {
        self.program
    }

    /// The program as the whole-std load elaborates it (`StdLoad::Whole`, surface.md
    /// §11), its files read through `loader` as this analysis's were: this analysis unless its
    /// elaboration left std items out, else the analysis of the same text loaded so, made on
    /// first use and kept.
    pub fn whole_std(&self, loader: &dyn Loader) -> &Analysis {
        if !matches!(&self.program, Ok(p) if !p.unreached.is_empty()) {
            return self;
        }
        self.whole.get_or_init(|| {
            let entry = self.entry_file();
            let src = self.sources.text(entry).expect("the entry file's text");
            let opts = LoadOptions {
                std: surface::StdLoad::Whole,
                ..self.opts
            };
            Box::new(Analysis::load(self.sources.name(entry), src, loader, opts))
        })
    }

    /// The program's check: diagnostics, interfaces, summaries and what it gave the nodes a run
    /// or lowering reads (`check::report`), computed on first use.
    pub fn report(&self) -> Result<&Report, &Failure> {
        let prog = self.program()?;
        Ok(self.check(prog, None).expect("uncancellable"))
    }

    /// `report()`, cancelled when `watch`'s cancel becomes true, also while it waits for a
    /// concurrent caller's check (`check`), telling `watch` its progress. A rejected surface
    /// program's `rest` is checked under `watch` instead.
    pub fn report_watched(&self, watch: Watch<'_>) -> Option<Result<&Report, &Failure>> {
        match self.program() {
            Ok(prog) => self.check(prog, Some(watch)).map(Ok),
            Err(e) => self.rest_watched(Some(watch)).map(|_| Err(e)),
        }
    }

    /// What of a rejected surface program is still checked (surface.md §1 "Errors of every
    /// phase"): the program, its `const`s evaluated, with its check and the names its messages
    /// show; `None` for a program that elaborated, or when no part of it is left to check.
    pub fn rest(&self) -> Option<(&Program, &Report, &surface::Names)> {
        self.rest_watched(None).expect("uncancellable")
    }

    /// The declarations `rest` removed of the program as written (`surface::Removed`); none for
    /// a program that elaborated, or when no part of it is left to check.
    pub fn removed(&self) -> &[surface::Removed] {
        self.rest.as_ref().map_or(&[], |r| &r.removed)
    }

    /// `rest`, `None` when `watch`'s cancel becomes true.
    fn rest_watched(
        &self,
        watch: Option<Watch<'_>>,
    ) -> Option<Option<(&Program, &Report, &surface::Names)>> {
        let Some(rest) = &self.rest else {
            return Some(None);
        };
        if self.rest_report.get().is_none() {
            let first = rest.program.clone();
            let (prog, seed) = match first.consts.is_empty() {
                true => (first, None),
                false => match comptime::evaluate(first, None, watch) {
                    Ok(e) => (e.program, e.seed),
                    Err(_) => return None,
                },
            };
            let report = match seed {
                Some(s) => s.report(&prog, watch)?,
                None => check::report(&prog, None, watch)?,
            };
            let _ = self.rest_report.set((prog, report));
        }
        let (prog, report) = self.rest_report.get().expect("set above");
        Some(Some((prog, report, &rest.names)))
    }

    /// The report of `prog`, this analysis's program: `check::report` reusing the checks
    /// `comptime` or the earlier analysis ran (`seed`) when there are any, computed once. The
    /// check runs under the `seed` lock, so a concurrent caller (a language server's query
    /// beside its diagnostics) waits for it instead of checking again; a cancelled check leaves
    /// the seed to the next.
    fn check(&self, prog: &Program, watch: Option<Watch<'_>>) -> Option<&Report> {
        if let Some(r) = self.report.get() {
            return Some(r);
        }
        let mut seed = self.lock_seed(watch)?;
        if let Some(r) = self.report.get() {
            return Some(r);
        }
        let reuse = seed.as_ref().map(comptime::Seed::reuse);
        let r = match &self.key {
            Some(key) => kept::report(key, prog, reuse, self.opts, watch)?,
            None => check::report(prog, reuse, watch)?,
        };
        *seed = None;
        Some(self.report.get_or_init(|| r))
    }

    /// The run-order graph of the program's check (`check::run_graph`), which the
    /// control-conformance oracle reads beside `report`: taken from the same check pass when
    /// `report` has not run yet, which then answers that pass's report (a cold one, the `seed`
    /// dropped), so an oracle asking for both checks the program once.
    pub fn run_graph(&self) -> Result<&conform::Graph, &Failure> {
        let prog = self.program()?;
        if let Some(g) = self.graph.get() {
            return Ok(g);
        }
        let mut seed = self.lock_seed(None).expect("uncancellable");
        let g = match self.report.get() {
            Some(_) => check::run_graph(prog),
            None => {
                let (r, g) = check::report_and_graph(prog);
                *seed = None;
                let _ = self.report.set(r);
                g
            }
        };
        Ok(self.graph.get_or_init(|| g))
    }

    /// The `seed` lock. A watched caller waits for it polling its cancel, so a check another
    /// thread runs under the lock never holds up a cancelled one; `None` once cancelled. A
    /// panicked holder's state is kept: its check set nothing (`report` is set only after one
    /// completes).
    #[expect(
        clippy::disallowed_methods,
        reason = "sleeps only under a `Watch`, which only the LSP gives"
    )]
    fn lock_seed(
        &self,
        watch: Option<Watch<'_>>,
    ) -> Option<MutexGuard<'_, Option<comptime::Seed>>> {
        let Some(w) = watch else {
            return Some(self.seed.lock().unwrap_or_else(|e| e.into_inner()));
        };
        loop {
            match self.seed.try_lock() {
                Ok(seed) => return Some(seed),
                Err(TryLockError::Poisoned(e)) => return Some(e.into_inner()),
                Err(TryLockError::WouldBlock) if w.cancel.load(Ordering::Relaxed) => return None,
                Err(TryLockError::WouldBlock) => std::thread::sleep(SEED_POLL),
            }
        }
    }

    /// The index a checked run or a native build uses, `None` unless the program parsed and its
    /// check (`report`) accepts it: name resolution, and what that one check gave the nodes they
    /// read (`check::Literals`: unsuffixed literal widths, `with`/`loop`/`let` types).
    pub fn accepted(&self) -> Option<Index<'_>> {
        let r = self.report().ok().filter(|r| r.diags.is_empty())?;
        Some(Index::new(self.program().ok()?).with_literals(Cow::Borrowed(&r.literals)))
    }

    /// The index an unchecked run uses: name resolution alone, so every unsuffixed literal is an
    /// `Int`.
    pub fn unchecked_index(&self) -> Result<Index<'_>, &Failure> {
        Ok(Index::new(self.program()?))
    }

    /// `Earlier::reanalyse` of what this analysis leaves (`into_earlier`).
    pub fn reanalyse(
        self,
        path: &str,
        src: &str,
        loader: &dyn Loader,
        opts: LoadOptions,
        watch: Option<Watch<'_>>,
    ) -> Result<Analysis, Earlier> {
        self.into_earlier()
            .reanalyse(path, src, loader, opts, watch)
    }

    /// What this analysis leaves the next of its edited program: its report (or, if none was
    /// asked for, the checks its `comptime` ran or the earlier analysis's) with the program it
    /// checked, and its `const` evaluations. Nothing if it ran no check and kept none.
    pub fn into_earlier(self) -> Earlier {
        let surface = self.elaboration.is_some();
        let seed = self.seed.into_inner().unwrap_or_else(|e| e.into_inner());
        let checked = match (self.program, self.report.into_inner(), seed) {
            (Ok(old), Some(report), _) => Some(comptime::Seed::new(old, report)),
            (Ok(old), None, Some(seed)) => Some(seed.holding(old)),
            // A program that did not parse kept its predecessor's check, which holds the
            // program it checked.
            (Err(_), _, seed) => seed,
            (Ok(_), None, None) => None,
        };
        Earlier {
            reuse: checked.map(|s| (s, self.comptime.unwrap_or_default())),
            surface,
            base: self.elaboration.and_then(|e| e.base),
        }
    }

    /// The user file positions name by default: the surface entry file, or the Core W file.
    pub fn entry_file(&self) -> FileId {
        match self.elaboration {
            Some(_) => FileId::ENTRY,
            None => FileId::USER,
        }
    }

    /// The program's user files with their paths: a surface program's entry first, then each
    /// module it loaded (surface.md §1); a Core W program's one file.
    pub fn user_files(&self) -> impl Iterator<Item = (FileId, &str)> {
        let surface = (self.elaboration.iter()).flat_map(|e| e.files.iter());
        let core =
            (self.elaboration.is_none()).then(|| (FileId::USER, self.sources.name(FileId::USER)));
        surface.map(|f| (f.id, f.name.as_str())).chain(core)
    }

    /// Whether user file `file` is read as a header (surface.md §11): a std module in a program
    /// of another package, of which this program reads the committed interface. No other
    /// module is one: a dependency's is loaded whole.
    pub fn header_file(&self, file: FileId) -> bool {
        (self.elaboration.iter())
            .flat_map(|e| &e.files)
            .any(|f| f.id == file && f.header)
    }

    /// Every interface of the program's check (`check::Report::interfaces`), rendered on first
    /// use.
    pub fn interfaces(&self) -> Result<&[ItemInterface], &Failure> {
        Ok(self.report()?.interfaces(self.program()?))
    }

    /// The interfaces `weir interface` prints: every checked item's but std's, which is no
    /// program's own code (a check reads std's functions as headers and checks the std units
    /// it reaches, decision 2440), and but the `const`s elaboration named (`const _`, and those
    /// lifted out of expressions, whose values the items using them write, decision 11912).
    pub fn printed_interfaces(&self) -> Result<impl Iterator<Item = &ItemInterface>, &Failure> {
        let names = self.elaboration().and_then(|e| e.names.as_ref());
        let own = move |i: &&ItemInterface| {
            !stdlib::is_std(std::path::Path::new(self.sources.name(i.decl.file)))
                && !matches!(&i.item, check::InterfaceItem::Const(n)
                    if names.is_some_and(|ns| ns.lifted(n)))
        };
        Ok(self.interfaces()?.iter().filter(own))
    }

    /// The user file at `path`, if the program has one.
    pub fn file_named(&self, path: &str) -> Option<FileId> {
        self.user_files()
            .find(|&(_, n)| n == path)
            .map(|(id, _)| id)
    }

    /// What the check believed at line `line` of the entry file (`check::explain`).
    pub fn explain(&self, line: u32) -> Result<Explanation, &Failure> {
        self.explain_in(self.entry_file(), line)
    }

    /// What the check believed at `line` of user file `file`: a surface file of the program (the
    /// entry or a module), or the Core W file. Any other file has no checked line.
    pub fn explain_in(&self, file: FileId, line: u32) -> Result<Explanation, &Failure> {
        let ex = self.explain_watched(file, line, None);
        ex.expect("uncancellable")
    }

    /// `explain_in`, cancelled when `watch`'s cancel becomes true.
    pub fn explain_watched(
        &self,
        file: FileId,
        line: u32,
        watch: Option<Watch<'_>>,
    ) -> Option<Result<Explanation, &Failure>> {
        match self.program() {
            Ok(prog) => check::explain(prog, &self.sources, file, line, watch).map(Ok),
            Err(e) => Some(Err(e)),
        }
    }

    /// The types the check gives the expressions starting in bytes `lo..=hi` of user file
    /// `file` (`check::explain_types`): one check for a range, cancelled when `watch`'s cancel
    /// becomes true.
    pub fn explain_types_watched(
        &self,
        file: FileId,
        range: (u32, u32),
        watch: Option<Watch<'_>>,
    ) -> Option<Result<Explanation, &Failure>> {
        match self.program() {
            Ok(prog) => check::explain_types(prog, &self.sources, file, range, watch).map(Ok),
            Err(e) => Some(Err(e)),
        }
    }
}
