//! Std lowered once, as a value (surface.md §11 "Std lowered once"): std's embedded modules a
//! program loads, lowered alone over the prelude, their implicit drops elaborated, every table
//! frozen; a program outside std loading std whole is lowered over it (`StdBase::lower`), its
//! own items numbered after std's, each table it writes holding only what it adds. Std's text is
//! constant per binary and its files' ids are their places in it (`FileId::EMBEDDED`), so one
//! base serves every program loading the same modules, read the same way: it lives while an
//! analysis lowered over it does (`KeptBase`), and the process finds it again while one does
//! (`StdBase::cached`).

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::time::Duration;

use super::super::nav::Nav;
use super::super::{ExprTypes, Names, SourceFile, SurfaceError, read::ast};
use super::env::Env;
use super::items::Lowering;
use super::{Failed, LeftOut, Lowered, Opaque, Output, Prefix, Std};
use crate::syntax::{ExprId, ItemId, Program, SourceMap, Span};

/// What names a base: the embedded std modules it lowers, by their places in std, ascending,
/// and whether they are read as headers (surface.md §11 "Headers").
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct StdKey {
    pub modules: Vec<u32>,
    pub headers: bool,
}

/// Std's lowering, frozen: what every program lowered over it shares and none writes.
pub(crate) struct StdBase {
    env: Env,
    nav: Arc<Nav>,
    prog: Program,
    types: Arc<ExprTypes>,
    try_exits: HashSet<ExprId>,
    origins: Vec<(ItemId, Span)>,
    copied: super::rows::Copied,
    elaborated: Prefix,
    /// The file declaring each of std's items, by Core W name, which a program's crossing into
    /// std reads (`Lowering::item_files`).
    item_files: Arc<crate::fxhash::FxMap<String, crate::syntax::FileId>>,
}

/// One base, set once by the thread building it: `None` when std's modules alone report an
/// error (or their lowering panicked), which no base holds.
type Cell = OnceLock<Option<StdBase>>;

/// A base an analysis was lowered over, or waits for: what keeps it alive (`StdBase::cached`).
#[derive(Clone)]
pub struct KeptBase(Arc<Cell>);

impl KeptBase {
    /// The base, once built; `None` when std's modules report an error.
    pub(crate) fn base(&self) -> Option<&StdBase> {
        self.0.get().and_then(Option::as_ref)
    }
}

impl std::fmt::Debug for KeptBase {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KeptBase").finish_non_exhaustive()
    }
}

/// A key this process asked for: its base while an analysis holds it, and how many times it
/// was built.
struct Entry {
    key: StdKey,
    kept: Weak<Cell>,
    builds: usize,
}

/// Every key this process asked for, a few per server: the cache holds no base alive itself.
static BASES: Mutex<Vec<Entry>> = Mutex::new(Vec::new());

/// How often a watched analysis waiting for a base another thread builds reads its cancel.
const BASE_POLL: Duration = Duration::from_millis(5);

impl StdBase {
    /// Std's `files` (embedded modules, each described in `source_files`, their texts in
    /// `sources`) lowered alone over `prelude`, read with the committed entries of `opaque`,
    /// their implicit drops elaborated; `None` when they report an error, which no base holds.
    pub(crate) fn build(
        source_files: &[SourceFile],
        sources: &SourceMap,
        files: &[ast::File],
        prelude: Program,
        opaque: &Opaque,
    ) -> Option<StdBase> {
        let none = LeftOut::default();
        let lowering = Lowering::new(prelude).exporting();
        let lowering =
            lowering.lower_files(source_files, sources, files, opaque, &none, Std::Whole, &[]);
        if lowering.env.report.has_errors() {
            return None;
        }
        let Lowering {
            env,
            out,
            origins,
            copied,
            elaborated,
            item_files,
            ..
        } = lowering.elaborate_drops()?;
        let Output {
            prog,
            types,
            try_exits,
            ..
        } = out;
        let (env, nav) = env.freeze(sources);
        Some(StdBase {
            env,
            nav: Arc::new(nav),
            elaborated,
            prog,
            types: Arc::new(types),
            try_exits,
            origins,
            copied: copied.freeze(),
            item_files,
        })
    }

    /// The base `key` names: the one an analysis of this process still holds, else the one
    /// `build` makes on this thread, which a caller asking meanwhile waits for. A watched
    /// caller (`cancel`) waits reading its cancel: `Err` once it is set, holding the base being
    /// built for its next analysis. The build reads no cancel, as a program's lowering reads
    /// none: built on a thread of its own, it cost the server 44 MiB of peak memory.
    #[expect(
        clippy::disallowed_methods,
        reason = "sleeps only under a cancel, which only the LSP gives"
    )]
    pub(crate) fn cached(
        key: StdKey,
        build: impl FnOnce() -> Option<StdBase>,
        cancel: Option<&AtomicBool>,
    ) -> Result<KeptBase, KeptBase> {
        let (cell, fresh) = {
            let mut bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
            let at = match bases.iter().position(|e| e.key == key) {
                Some(at) => at,
                None => {
                    let kept = Weak::new();
                    bases.push(Entry {
                        key,
                        kept,
                        builds: 0,
                    });
                    bases.len() - 1
                }
            };
            let entry = &mut bases[at];
            match entry.kept.upgrade() {
                Some(cell) => (cell, false),
                None => {
                    let cell = Arc::new(Cell::new());
                    entry.kept = Arc::downgrade(&cell);
                    entry.builds += 1;
                    (cell, true)
                }
            }
        };
        // A panic in std's lowering leaves no base: each program then lowers std with its own
        // files, meeting it on its own thread.
        let build = move || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(build))
                .ok()
                .flatten()
        };
        match (fresh, cancel) {
            (true, _) => {
                cell.get_or_init(build);
            }
            (false, None) => {
                cell.wait();
            }
            (false, Some(cancel)) => {
                while cell.get().is_none() {
                    if cancel.load(Ordering::Relaxed) {
                        return Err(KeptBase(cell));
                    }
                    std::thread::sleep(BASE_POLL);
                }
            }
        }
        Ok(KeptBase(cell))
    }

    /// The program whose own `files` (each described in `source_files`, as std's, their texts
    /// in `sources`) are lowered over this base without what `left_out` says, read with the
    /// committed entries of `opaque`: what `lower::lower` answers of std's files and these.
    pub(crate) fn lower(
        &self,
        source_files: &[SourceFile],
        sources: &SourceMap,
        files: &[ast::File],
        opaque: &Opaque,
        left_out: &LeftOut,
        judged: &[crate::syntax::FileId],
    ) -> (Nav, Names, Vec<SurfaceError>, Result<Lowered, Failed>) {
        let lowering = Lowering {
            env: self.env.over(Arc::clone(&self.nav)),
            out: Output {
                prog: self.prog.clone(),
                types: ExprTypes::over(Arc::clone(&self.types)),
                try_exits: self.try_exits.clone(),
                closures: Vec::new(),
                instances: Vec::new(),
                failed_bodies: Vec::new(),
            },
            origins: self.origins.clone(),
            copied: self.copied.clone(),
            sets: 1,
            elaborated: self.elaborated,
            item_files: Arc::clone(&self.item_files),
            export: false,
        };
        let lowering = (lowering).lower_files(
            source_files,
            sources,
            files,
            opaque,
            left_out,
            Std::Whole,
            judged,
        );
        lowering.finish(sources)
    }

    /// Each key this process asked for, with how many times its base was built.
    pub(crate) fn builds() -> Vec<(StdKey, usize)> {
        let bases = BASES.lock().unwrap_or_else(|e| e.into_inner());
        (bases.iter()).map(|e| (e.key.clone(), e.builds)).collect()
    }
}

/// A base is shared by every thread analysing a program over it.
const _: fn() = || {
    fn shared<T: Send + Sync>() {}
    shared::<StdBase>();
};
