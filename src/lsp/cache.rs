//! The analyses the diagnostics worker and the query threads share (L-Cache in
//! docs/state-machines.md): per document the latest analysis built, the claim of the thread
//! loading one, what a cancelled one left, the last navigation snapshot that covered it and the
//! last text whose program elaborated; `analysis_of` is how a thread gets one. Beside them, each
//! package's modules completion reads (`package_modules`), until a document is opened, saved or
//! closed.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use super::declared::modules::Modules;
use super::text::Edit;
use super::{DocEntry, OverlayLoader, doc_file, open_at};
use crate::check::Watch;
use crate::package;
use crate::surface::nav::Nav;
use crate::surface::read::ast::{Bodies, ItemAttr};
use crate::surface::read::cst::SyntaxKind;
use crate::surface::read::{lex, parse};
use crate::surface::{LoadOptions, MANIFEST, StdLoad};
use crate::syntax::FileId;
use crate::{Analysis, Earlier};

/// The open document a loaded file was read from, by URI and `seq`; `None`: read from disk, or
/// absent.
pub(super) type OpenRead = Option<(String, u64)>;

/// The files an analysis loaded besides its entry, each with the open document it read. The
/// analysis is of the documents as they are only while every file would read the same (`fresh`):
/// an edit, open or close of a module makes the analyses that loaded it stale, whatever their
/// entry's `seq`.
#[derive(Clone, Default)]
pub(super) struct Deps(Vec<(PathBuf, OpenRead)>);

impl Deps {
    pub(super) fn fresh(&self, docs: &HashMap<String, DocEntry>) -> bool {
        (self.0.iter()).all(|(path, read)| {
            open_at(docs, path).map(|(_, d)| d.seq) == read.as_ref().map(|(_, seq)| *seq)
        })
    }

    /// Whether the analysis loaded the file at `path`: read from the open document `uri`, or
    /// from disk by that path.
    fn loaded(&self, path: &Path, uri: Option<&str>) -> bool {
        (self.0.iter()).any(|(p, read)| match read {
            Some((u, _)) => uri == Some(u.as_str()),
            None => p == path,
        })
    }
}

/// The analysis of `doc`'s text, reusing what `prev` left when there is one, loading modules
/// from `docs`, other packages' as headers, as `weir check` does, with what it loaded; when
/// `watch`'s cancel becomes true, `Err` is what a later analysis may reuse instead. Whether it
/// needs a `main` is its `Role`'s.
pub(super) fn analyse(
    prev: Option<Earlier>,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    watch: Watch<'_>,
) -> Result<(Analysis, Deps), Earlier> {
    let opts = LoadOptions {
        headers: true,
        library: !Role::of(Path::new(&doc.path), &doc.text).needs_main(),
        imports: false,
        std: StdLoad::Whole,
        partial: crate::surface::Partial::Kept,
        blessing: false,
    };
    let loader = OverlayLoader {
        docs,
        read: Mutex::default(),
    };
    let an = match prev {
        Some(old) => old.reanalyse(&doc.path, &doc.text, &loader, opts, Some(watch)),
        None => Analysis::load_watched(&doc.path, &doc.text, &loader, opts, Some(watch)),
    }?;
    let read = loader.read.into_inner().unwrap_or_else(|e| e.into_inner());
    Ok((an, Deps(read)))
}

/// What a document is to the commands that take it, as its path, the manifest above it and its
/// declarations say (decisions 1531, 11765).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    /// A file in no package: a program of its own, which `weir check` and `weir run` take whole.
    Script,
    /// A file of a package with neither a `#[test]` function nor a `pub` item, which no file
    /// loads and `weir test` runs nothing of: a program, or a Core W file of a package.
    Binary,
    /// A file of a package (std's included) with a `pub` item: another file loads it.
    Library,
    /// A file of a package with a `#[test]` function, which `weir test` runs.
    Tests,
}

impl Role {
    /// The role of the document at `path` holding `text`, as `cli::hint_library` sorts a file
    /// with no `main`: its tests first, then its `pub` items. Its declarations are parsed alone.
    fn of(path: &Path, text: &str) -> Role {
        let dir = path.parent().unwrap_or(Path::new(""));
        if !matches!(package::site(dir), Ok(Some(_))) {
            return Role::Script;
        }
        if path.extension().is_none_or(|e| e != "weir") {
            return Role::Binary;
        }
        let (toks, errors) = lex::lex(FileId::ENTRY, text);
        let (root, _) = parse::parse_tokens(FileId::ENTRY, text, toks, errors, Bodies::Skip);
        let items = || root.child_nodes().filter(|n| n.kind != SyntaxKind::Use);
        if items().any(|n| n.has_attr(text, ItemAttr::Test)) {
            Role::Tests
        } else if items().any(|n| n.tokens().any(|t| t.text(text) == "pub")) {
            Role::Library
        } else {
            Role::Binary
        }
    }

    fn needs_main(self) -> bool {
        matches!(self, Role::Script | Role::Binary)
    }
}

/// A document's navigation index as the last analysis that covered it built it, with the text
/// that analysis parsed.
struct NavSnapshot {
    nav: Arc<Nav>,
    text: Arc<str>,
}

/// A document's last text an analysis settled to `Settled`, and that text's analysis once a
/// request needed it (`elaborated`): one of its own, so it never keeps `Published::latest`
/// from being reused (`take_prev`).
struct Elaborated {
    text: Arc<str>,
    an: Option<Arc<Analysis>>,
}

/// What a request falling back to an earlier text needs that text's analysis to have settled.
#[derive(Clone, Copy)]
pub(super) enum Settled {
    /// Its program elaborated: what reads the Core W program (inlay rows, signature help).
    Program,
    /// Its expressions have types (`Analysis::typed`), partial ones included: completion.
    Types,
}

/// A document's last texts, one for each `Settled`; one text when its program elaborated.
#[derive(Default)]
struct Lasts {
    program: Option<Elaborated>,
    types: Option<Elaborated>,
}

impl Lasts {
    fn get(&self, want: Settled) -> Option<&Elaborated> {
        match want {
            Settled::Program => self.program.as_ref(),
            Settled::Types => self.types.as_ref(),
        }
    }
}

/// An analysis a thread built: of its entry's text `seq`, having loaded `deps`.
struct Built {
    seq: u64,
    deps: Deps,
    an: Arc<Analysis>,
}

/// What the diagnostics worker and the query threads share, per document URI.
#[derive(Default)]
pub(super) struct Published {
    /// The analysis of the latest text any thread analysed.
    latest: HashMap<String, Built>,
    /// The `seq` of the text a thread is loading now (`Loading`): another thread that needs
    /// the same text's analysis waits for it rather than loading it twice.
    loading: HashMap<String, u64>,
    /// What a cancelled analysis left for the next.
    earlier: HashMap<String, Earlier>,
    /// The last navigation snapshot that covered the document, written by every analysis of it,
    /// so a query on text that does not parse maps from the last text that did.
    covering: HashMap<String, NavSnapshot>,
    /// The last texts whose program elaborated and whose expressions have types, written by
    /// every analysis of one, so a request on a text that has neither reads the last that did.
    elaborated: HashMap<String, Lasts>,
    /// What the latest published analysis loaded, kept while a new load of the document runs
    /// (`take_prev` leaves it), so its importers are known throughout (`importers`).
    loaded: HashMap<String, Deps>,
    /// The root of the package each document directory is in (`None`: in none), and each
    /// package's modules and its dependencies', enumerated once (`package_modules`), until
    /// `rescan` drops them.
    roots: HashMap<PathBuf, Option<PathBuf>>,
    packages: HashMap<PathBuf, Arc<Modules>>,
    /// How many times `rescan` ran: an enumeration begun before one is not kept.
    rescans: u64,
}

impl Published {
    /// The analysis of `doc`, `uri`'s text, with the modules it loads as `docs` has them, if a
    /// thread built it; with what it loaded.
    pub(super) fn current(
        &self,
        uri: &str,
        doc: &DocEntry,
        docs: &HashMap<String, DocEntry>,
    ) -> Option<(Arc<Analysis>, Deps)> {
        let b = self.latest.get(uri)?;
        (b.seq == doc.seq && b.deps.fresh(docs)).then(|| (Arc::clone(&b.an), b.deps.clone()))
    }

    /// The importers of the file at `path`, open as `uri` or not: the documents whose last
    /// published analysis loaded it, in URI order.
    pub(super) fn importers(&self, path: &Path, uri: Option<&str>) -> Vec<String> {
        let mut importers: Vec<String> = (self.loaded.iter())
            .filter(|(_, deps)| deps.loaded(path, uri))
            .map(|(u, _)| u.clone())
            .collect();
        importers.sort_unstable();
        importers
    }

    /// What a new analysis of `uri` reuses: the latest one, when no query still holds it, else
    /// what a cancelled one left.
    fn take_prev(&mut self, uri: &str) -> Option<Earlier> {
        let latest = (self.latest.remove(uri)).and_then(|b| Arc::try_unwrap(b.an).ok());
        (latest.map(Analysis::into_earlier)).or_else(|| self.earlier.remove(uri))
    }

    /// Publishes `an`, the analysis of `doc`, `uri`'s text, that loaded `deps`, unless one of a
    /// later text is.
    fn publish(&mut self, uri: &str, doc: &DocEntry, an: &Arc<Analysis>, deps: &Deps) {
        if (self.latest.get(uri)).is_some_and(|b| b.seq > doc.seq) {
            return;
        }
        if an.nav().covers(doc_file(an, &doc.path)) {
            let snap = NavSnapshot {
                nav: Arc::clone(an.nav()),
                text: Arc::clone(&doc.text),
            };
            self.covering.insert(uri.to_string(), snap);
        }
        if an.typed() {
            let last = || Elaborated {
                text: Arc::clone(&doc.text),
                an: None,
            };
            let lasts = self.elaborated.entry(uri.to_string()).or_default();
            if an.program().is_ok() {
                lasts.program = Some(last());
            }
            lasts.types = Some(last());
        }
        let built = Built {
            seq: doc.seq,
            deps: deps.clone(),
            an: Arc::clone(an),
        };
        self.latest.insert(uri.to_string(), built);
        self.loaded.insert(uri.to_string(), deps.clone());
    }

    /// Drops the analyses of `uri` and what they left: one panicked on it.
    pub(super) fn forget(&mut self, uri: &str) {
        self.latest.remove(uri);
        self.earlier.remove(uri);
        self.elaborated.remove(uri);
        self.loaded.remove(uri);
    }

    /// The analysis of `doc`, `uri`'s text, with the modules it loads as `docs` has them, if a
    /// thread built it; else the claim to load it (`loading`) with what the load reuses
    /// (`take_prev`), unless another thread is loading the same text.
    fn claim(&mut self, uri: &str, doc: &DocEntry, docs: &HashMap<String, DocEntry>) -> Claim {
        if let Some(built) = self.current(uri, doc, docs) {
            return Claim::Built(built);
        }
        if self.loading.get(uri) == Some(&doc.seq) {
            return Claim::Held;
        }
        let prev = self.take_prev(uri);
        self.loading.insert(uri.to_string(), doc.seq);
        Claim::Granted(prev)
    }

    /// Ends the claim to load `uri`'s text `seq`, unless a claim to load another text replaced it.
    fn release(&mut self, uri: &str, seq: u64) {
        if self.loading.get(uri) == Some(&seq) {
            self.loading.remove(uri);
        }
    }

    /// What a claimed load of `doc`, `uri`'s text, ends in: its analysis published, with what
    /// it loaded; or, cancelled, what it left kept for the next (`None`).
    fn settle(
        &mut self,
        uri: &str,
        doc: &DocEntry,
        loaded: Result<(Analysis, Deps), Earlier>,
    ) -> Option<(Arc<Analysis>, Deps)> {
        match loaded {
            Ok((an, deps)) => {
                let an = Arc::new(an);
                self.publish(uri, doc, &an, &deps);
                Some((an, deps))
            }
            Err(left) => {
                self.earlier.insert(uri.to_string(), left);
                None
            }
        }
    }

    /// The navigation index of the last analysis that covered `uri`, and the edit from the text
    /// it parsed to `text`.
    pub(super) fn covering(&self, uri: &str, text: &str) -> Option<(Arc<Nav>, Edit)> {
        let snap = self.covering.get(uri)?;
        Some((Arc::clone(&snap.nav), Edit::between(&snap.text, text)))
    }

    /// The analysis of the last text of `uri` that settled `want`, once one was kept, else that
    /// text.
    fn elaborated(&self, uri: &str, want: Settled) -> Option<LastElaborated> {
        let last = self.elaborated.get(uri)?.get(want)?;
        Some(match &last.an {
            Some(an) => LastElaborated::Built(Arc::clone(an)),
            None => LastElaborated::Text(Arc::clone(&last.text)),
        })
    }

    /// Keeps `an`, the analysis of `text`, as that of each last text of `uri` still `text`.
    fn keep_elaborated(&mut self, uri: &str, text: &Arc<str>, an: &Arc<Analysis>) {
        let Some(lasts) = self.elaborated.get_mut(uri) else {
            return;
        };
        for last in [&mut lasts.program, &mut lasts.types].into_iter().flatten() {
            if Arc::ptr_eq(&last.text, text) {
                last.an = Some(Arc::clone(an));
            }
        }
    }

    pub(super) fn close(&mut self, uri: &str) {
        self.forget(uri);
        self.covering.remove(uri);
    }

    /// What an open, save or close of the file at `path` does to the package listings, `canon`
    /// being its canonical path (`None`: on no disk): a manifest's, or a `.weir` file's that no
    /// listing holds or that is gone, may change what a package holds, so every listing is
    /// dropped (`rescan`); a `.weir` file a listing holds has only its own text read again.
    pub(super) fn touched(&mut self, path: &Path, canon: Option<&Path>) {
        if path.file_name() != Some(MANIFEST.as_ref()) {
            if path.extension().is_none_or(|e| e != "weir") {
                return;
            }
            let mut listed = false;
            for m in self.packages.values_mut() {
                if let Some(i) = canon.and_then(|c| m.position(c)) {
                    *m = Arc::new(m.reread(i));
                    listed = true;
                }
            }
            if listed {
                return;
            }
        }
        self.rescan();
    }

    /// Drops every package's listing.
    fn rescan(&mut self) {
        self.roots.clear();
        self.packages.clear();
        self.rescans += 1;
    }

    /// The modules of the package directory `dir` is in (`None`: in none), if a request listed
    /// them since the last `rescan`; else the count of rescans a listing it begins must find
    /// unchanged to be kept (`keep_listed`).
    fn listed(&self, dir: &Path) -> Result<Option<Arc<Modules>>, u64> {
        match self.roots.get(dir) {
            Some(root) => Ok(root.as_ref().and_then(|r| self.packages.get(r)).cloned()),
            None => Err(self.rescans),
        }
    }

    /// Keeps what a listing begun when `rescans` rescans had run found for `dir`: the root of
    /// its package and the package's modules; nothing once another rescan ran since, as the
    /// listing may have missed the file it was for.
    fn keep_listed(
        &mut self,
        dir: &Path,
        rescans: u64,
        root: Option<PathBuf>,
        modules: Option<&Arc<Modules>>,
    ) {
        if self.rescans != rescans {
            return;
        }
        if let (Some(root), Some(m)) = (&root, modules) {
            (self.packages.entry(root.clone())).or_insert_with(|| Arc::clone(m));
        }
        self.roots.insert(dir.to_path_buf(), root);
    }

    /// The modules of the package whose root is `root`, if a listing of another of its
    /// directories enumerated them since the last `rescan`.
    fn enumerated(&self, root: &Path) -> Option<Arc<Modules>> {
        self.packages.get(root).cloned()
    }
}

/// The modules of the package the documents in directory `dir` are in and of its dependencies,
/// enumerated by the first request that needs them since the last `rescan`, outside the lock;
/// `None` in no package.
pub(super) fn package_modules(shared: &Shared, dir: &Path) -> Option<Arc<Modules>> {
    let rescans = match lock(shared).listed(dir) {
        Ok(modules) => return modules,
        Err(rescans) => rescans,
    };
    let site = package::site(dir).ok().flatten();
    let modules = site.as_ref().map(|s| {
        let known = lock(shared).enumerated(&s.canon);
        known.unwrap_or_else(|| Arc::new(Modules::enumerate(s)))
    });
    let root = site.map(|s| s.canon);
    lock(shared).keep_listed(dir, rescans, root, modules.as_ref());
    modules
}

/// What `Published::elaborated` holds of a document: the analysis a completion built, or the
/// text to build it of.
enum LastElaborated {
    Built(Arc<Analysis>),
    Text(Arc<str>),
}

pub(super) type Shared = Arc<Mutex<Published>>;

/// The shared state; a thread that panicked holding it left it whole, as every update is one
/// map operation.
pub(super) fn lock(shared: &Shared) -> std::sync::MutexGuard<'_, Published> {
    shared.lock().unwrap_or_else(|e| e.into_inner())
}

/// How often a thread waiting for another's load of the same text reads its cancel.
const LOAD_POLL: Duration = Duration::from_millis(5);

/// What `Published::claim` gives a thread that needs an analysis.
enum Claim {
    /// The analysis a thread built, with what it loaded.
    Built((Arc<Analysis>, Deps)),
    /// The claim to load it, and what the load reuses.
    Granted(Option<Earlier>),
    /// Another thread is loading the same text.
    Held,
}

/// A thread's claim to load `uri`'s text `seq` (`Published::claim`), released when dropped,
/// so a load that is cancelled or panics never leaves another thread waiting.
struct Loading<'a> {
    shared: &'a Shared,
    uri: &'a str,
    seq: u64,
}

impl Drop for Loading<'_> {
    fn drop(&mut self) {
        lock(self.shared).release(self.uri, self.seq);
    }
}

/// The analysis of `doc`, `uri`'s text, with the modules it loads as `docs` has them: the one a
/// thread built, once a thread loading it now is done, else one built here from what the last
/// analysis of `uri` left, and published; with what it loaded. `None` when `watch` cancels it,
/// also while waiting, which leaves what the load would have reused to the next.
pub(super) fn analysis_of(
    shared: &Shared,
    uri: &str,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    watch: Watch<'_>,
) -> Option<(Arc<Analysis>, Deps)> {
    let (claim, prev) = loop {
        let claimed = lock(shared).claim(uri, doc, docs);
        match claimed {
            Claim::Built(built) => return Some(built),
            Claim::Granted(prev) => {
                let claim = Loading {
                    shared,
                    uri,
                    seq: doc.seq,
                };
                break (claim, prev);
            }
            Claim::Held => {}
        }
        if watch.cancel.load(Ordering::Relaxed) {
            return None;
        }
        std::thread::sleep(LOAD_POLL);
    };
    let loaded = analyse(prev, doc, docs, watch);
    let built = lock(shared).settle(uri, doc, loaded);
    drop(claim);
    built
}

/// The analysis of the last text of `uri` that settled `want` (`Published::elaborated`), built
/// here and kept when no thread has yet: with the modules it loads as `docs` has them now.
/// `None` when no text of `uri` settled it, or once `watch` cancels the load.
pub(super) fn elaborated(
    shared: &Shared,
    uri: &str,
    want: Settled,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    watch: Watch<'_>,
) -> Option<Arc<Analysis>> {
    let last = lock(shared).elaborated(uri, want)?;
    let text = match last {
        LastElaborated::Built(an) => return Some(an),
        LastElaborated::Text(text) => text,
    };
    let then = DocEntry {
        text: Arc::clone(&text),
        ..doc.clone()
    };
    let (an, _) = analyse(None, &then, docs, watch).ok()?;
    let an = Arc::new(an);
    lock(shared).keep_elaborated(uri, &text, &an);
    Some(an)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A package listing begun before a `rescan` is not kept: it may have missed the module file
    /// whose open, save or close ran the rescan. One begun after it is.
    #[test]
    fn a_listing_begun_before_a_rescan_is_not_kept() {
        let mut p = Published::default();
        let dir = Path::new("/weir-lsp-listing");
        let Err(begun) = p.listed(dir) else {
            panic!("nothing listed yet");
        };
        p.rescan();
        p.keep_listed(dir, begun, None, None);
        let Err(begun) = p.listed(dir) else {
            panic!("kept across the rescan");
        };
        p.keep_listed(dir, begun, None, None);
        assert!(matches!(p.listed(dir), Ok(None)), "kept, in no package");
    }
}
