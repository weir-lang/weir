//! The diagnostics worker (L-Worker and L-Progress in docs/state-machines.md): the one publisher
//! of `publishDiagnostics`, which analyses the most recently edited document and shows, per URI,
//! what every open document's last fresh analysis reports there.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::time::{Duration, Instant};

use super::cache::{Deps, Shared, analysis_of, lock};
use super::protocol::{
    Outbox, internal_error, make_lsp_diag, make_publish_diagnostics, make_use_hint, path_to_uri,
    rpc, show_error,
};
use super::text::{FileLines, Lines, position, position_range};
use super::{DocEntry, guarded};
use crate::check::{self, Watch};
use crate::diagnostics::{self, Code, Location, Scope, Severity};
use crate::json::Json;
use crate::surface::SRule;
use crate::syntax::{FileId, PRELUDE_NAME};
use crate::{Analysis, package};

pub(super) enum WorkerMsg {
    /// The client shows work-done progress (`window.workDoneProgress`), so each analysis
    /// reports its own (`WorkDone`).
    ShowProgress,
    /// The client asks again for its inlay hints when told to
    /// (`workspace/inlayHint/refresh`), so a document re-checked for a module's edit, whose
    /// hints it would not ask for, tells it (`WorkerState::refreshes`).
    RefreshInlayHints,
    /// The client takes a diagnostic's `relatedInformation`
    /// (`textDocument.publishDiagnostics.relatedInformation`), so its notes and chain go there.
    RelatedInformation,
    Update(String, DocEntry),
    Close(String),
    Stop,
}

/// What an analysis is in, as its progress names it.
#[derive(Clone, Copy)]
enum Stage {
    /// Loading the program, including the checks of its `const`s' reaches (`comptime`).
    Load,
    /// The program's check.
    Check,
}

/// The least time between two progress reports: a check runs thousands of instance checks a
/// second, and a check shorter than this reports only its begin and end.
const REPORT_EVERY: Duration = Duration::from_millis(50);

/// One analysis's work-done progress (`$/progress`): its token is created and begun when made
/// and ended when dropped, so an analysis cancelled or superseded ends its own.
struct WorkDone<'a> {
    out: &'a Outbox,
    token: Json,
    stage: Cell<Stage>,
    /// The highest percentage reported: the client is told only a rising one, though the next
    /// round's queue or a check created on the way lowers the check's own fraction.
    percent: Cell<i64>,
    last: Cell<Instant>,
}

impl<'a> WorkDone<'a> {
    /// Creates token `n` and begins its progress, titled after the document at `path`.
    fn begin(out: &'a Outbox, n: u64, path: &str) -> WorkDone<'a> {
        let token = Json::Str(format!("weir/check/{n}"));
        let create = rpc([
            ("id", Json::Str(format!("weir/progress/{n}"))),
            ("method", Json::Str("window/workDoneProgress/create".into())),
            ("params", Json::obj([("token", token.clone())])),
        ]);
        out.send(create);
        let name = Path::new(path)
            .file_name()
            .map_or(path.into(), |n| n.to_string_lossy());
        let done = WorkDone {
            out,
            token,
            stage: Cell::new(Stage::Load),
            percent: Cell::new(0),
            last: Cell::new(Instant::now()),
        };
        done.send([
            ("kind", Json::Str("begin".into())),
            ("title", Json::Str(format!("checking {name}"))),
            ("cancellable", Json::Bool(false)),
            ("percentage", Json::Int(0)),
        ]);
        done
    }

    fn send<'k>(&self, value: impl IntoIterator<Item = (&'k str, Json)>) {
        let params = Json::obj([("token", self.token.clone()), ("value", Json::obj(value))]);
        let msg = rpc([
            ("method", Json::Str("$/progress".into())),
            ("params", params),
        ]);
        self.out.send(msg);
    }

    fn checking(&self) {
        self.stage.set(Stage::Check);
    }

    /// Reports `p`, at most once per `REPORT_EVERY`; a percentage only for the program's check.
    fn tick(&self, p: check::Progress) {
        let now = Instant::now();
        if now.duration_since(self.last.get()) < REPORT_EVERY {
            return;
        }
        self.last.set(now);
        let check::Progress {
            round,
            checked,
            queued,
        } = p;
        let of = checked + queued;
        let kind = ("kind", Json::Str("report".into()));
        match self.stage.get() {
            Stage::Load => {
                let msg = format!("consts: round {round}, {checked}/{of}");
                self.send([kind, ("message", Json::Str(msg))]);
            }
            Stage::Check => {
                let percent = (self.percent.get()).max((checked * 100 / of) as i64);
                self.percent.set(percent);
                let msg = format!("round {round}, {checked}/{of}");
                self.send([
                    kind,
                    ("message", Json::Str(msg)),
                    ("percentage", Json::Int(percent)),
                ]);
            }
        }
    }
}

impl Drop for WorkDone<'_> {
    fn drop(&mut self) {
        self.send([("kind", Json::Str("end".into()))]);
    }
}

/// The diagnostics worker's state: the open documents as it last heard of them, those still to
/// analyse (the most recently edited last, and analysed first), what each document's last
/// analysis loaded, the diagnostics each analysis shows per URI, and, when the client shows
/// progress, the number of progress tokens made so far. The worker is the one publisher of
/// diagnostics: a URI shows the diagnostics every open document's last analysis reports there,
/// each once, so closing a document withdraws what its analysis showed in the files it loaded.
pub(super) struct WorkerState {
    out: Outbox,
    docs: HashMap<String, DocEntry>,
    dirty: Vec<String>,
    deps: HashMap<String, Deps>,
    /// Per target URI, the diagnostics there of each document's analysis.
    shown: HashMap<String, BTreeMap<String, Vec<Json>>>,
    /// Per document, the URIs its analysis shows diagnostics in (its own included).
    targets: HashMap<String, Vec<String>>,
    tokens: Option<u64>,
    /// When the client takes `workspace/inlayHint/refresh`, how many were sent.
    refreshes: Option<u64>,
    /// The documents dirty for a module's edit, not their own (`dirty_dependents`).
    for_modules: HashSet<String>,
    /// Whether diagnostics carry `relatedInformation` (`WorkerMsg::RelatedInformation`).
    related: bool,
}

impl WorkerState {
    pub(super) fn new(out: Outbox) -> WorkerState {
        WorkerState {
            out,
            docs: HashMap::new(),
            dirty: Vec::new(),
            deps: HashMap::new(),
            shown: HashMap::new(),
            targets: HashMap::new(),
            tokens: None,
            refreshes: None,
            for_modules: HashSet::new(),
            related: false,
        }
    }

    /// Applies `msg`; `false` on `Stop`.
    fn apply(&mut self, msg: WorkerMsg) -> bool {
        match msg {
            WorkerMsg::ShowProgress => {
                self.tokens.get_or_insert(0);
            }
            WorkerMsg::RefreshInlayHints => {
                self.refreshes.get_or_insert(0);
            }
            WorkerMsg::RelatedInformation => self.related = true,
            WorkerMsg::Update(uri, entry) => {
                self.docs.insert(uri.clone(), entry);
                self.clean(&uri);
                self.for_modules.remove(&uri);
                self.dirty.push(uri);
                self.dirty_dependents();
            }
            WorkerMsg::Close(uri) => {
                self.docs.remove(&uri);
                self.clean(&uri);
                self.deps.remove(&uri);
                self.for_modules.remove(&uri);
                self.unshow(&uri);
                self.dirty_dependents();
            }
            WorkerMsg::Stop => return false,
        }
        true
    }

    /// `uri` is no longer to analyse.
    fn clean(&mut self, uri: &str) {
        self.dirty.retain(|u| u != uri);
    }

    /// Applies every queued message; `false` on `Stop`.
    fn drain(&mut self, rx: &mpsc::Receiver<WorkerMsg>) -> bool {
        rx.try_iter().all(|msg| self.apply(msg))
    }

    /// Marks dirty, to be analysed after the documents already dirty, each open document whose
    /// last analysis loaded a module that no longer reads the same.
    fn dirty_dependents(&mut self) {
        let stale: Vec<String> = (self.deps.iter())
            .filter(|(u, _)| self.docs.contains_key(*u) && !self.dirty.contains(u))
            .filter(|(_, d)| !d.fresh(&self.docs))
            .map(|(u, _)| u.clone())
            .collect();
        for u in stale {
            self.for_modules.insert(u.clone());
            self.dirty.insert(0, u);
        }
    }

    /// Makes `by_uri` what `entry`'s analysis shows, and publishes each URI that changes.
    fn show(&mut self, entry: &str, by_uri: BTreeMap<String, Vec<Json>>) {
        let now = by_uri.keys().cloned().collect();
        let was = self
            .targets
            .insert(entry.to_string(), now)
            .unwrap_or_default();
        let mut touched: BTreeSet<String> = was.into_iter().collect();
        for t in &touched {
            if !by_uri.contains_key(t) {
                self.withdraw(t, entry);
            }
        }
        for (t, diags) in by_uri {
            (self.shown.entry(t.clone()).or_default()).insert(entry.to_string(), diags);
            touched.insert(t);
        }
        touched.iter().for_each(|t| self.publish(t));
    }

    /// Withdraws what `entry`'s analysis showed, its own URI included, and publishes each URI.
    fn unshow(&mut self, entry: &str) {
        let was = self.targets.remove(entry).unwrap_or_default();
        let touched: BTreeSet<String> = was.into_iter().chain([entry.to_string()]).collect();
        for t in &touched {
            self.withdraw(t, entry);
        }
        touched.iter().for_each(|t| self.publish(t));
    }

    fn withdraw(&mut self, target: &str, entry: &str) {
        if let Some(by_entry) = self.shown.get_mut(target) {
            by_entry.remove(entry);
            if by_entry.is_empty() {
                self.shown.remove(target);
            }
        }
    }

    /// Publishes what `target` shows: every analysis's diagnostics there, each once.
    fn publish(&self, target: &str) {
        let mut diags: Vec<Json> = Vec::new();
        // The diagnostics kept, by their text: equal diagnostics (which hold no `Json::Num`)
        // read the same.
        let mut by_text: HashMap<String, Vec<usize>> = HashMap::new();
        for d in self
            .shown
            .get(target)
            .into_iter()
            .flat_map(|e| e.values().flatten())
        {
            let same = by_text.entry(d.to_string()).or_default();
            if !same.iter().any(|&i| diags[i] == *d) {
                same.push(diags.len());
                diags.push(d.clone());
            }
        }
        let version = self.docs.get(target).and_then(|d| d.version);
        (self.out).send(make_publish_diagnostics(target, version, diags));
    }

    /// The diagnostics worker: analyses and checks the most recently edited dirty document, then
    /// publishes its diagnostics if no edit made them stale: neither its own text nor a module it
    /// loaded changed meanwhile. Any edit cancels the analysis in progress, which a later round
    /// resumes from what it left; one that panics is reported with `window/showMessage`, and the
    /// document waits for its next edit.
    pub(super) fn run(
        mut self,
        rx: mpsc::Receiver<WorkerMsg>,
        cancel: Arc<AtomicBool>,
        shared: Shared,
    ) {
        let out = self.out.clone();
        loop {
            while self.dirty.is_empty() {
                let Ok(msg) = rx.recv() else {
                    return;
                };
                if !self.apply(msg) {
                    return;
                }
            }
            cancel.store(false, Ordering::Relaxed);
            if !self.drain(&rx) {
                return;
            }

            let Some(uri) = self.dirty.last().cloned() else {
                continue;
            };
            let Some(doc) = self.docs.get(&uri).cloned() else {
                self.dirty.pop();
                continue;
            };
            let done = (self.tokens.as_mut()).map(|n| {
                *n += 1;
                WorkDone::begin(&out, *n, &doc.path)
            });
            let tick = |p| {
                if let Some(d) = &done {
                    d.tick(p);
                }
            };
            let watch = Watch {
                cancel: &cancel,
                progress: &tick,
            };
            let diagnose = || {
                let (an, deps) = analysis_of(&shared, &uri, &doc, &self.docs, watch)?;
                if let Some(d) = &done {
                    d.checking();
                }
                let _ = an.report_watched(watch)?;
                let related = self.related;
                let by_uri = collect_diagnostics(&an, &uri, &doc.path, &self.docs, related);
                Some((by_uri, deps))
            };
            let (by_uri, deps) = match guarded(diagnose) {
                Ok(Some(diagnosed)) => diagnosed,
                Ok(None) => continue,
                Err(panic) => {
                    self.clean(&uri);
                    lock(&shared).forget(&uri);
                    out.send(show_error(&internal_error(
                        &format!("checking {}", doc.path),
                        &panic,
                    )));
                    continue;
                }
            };

            if !self.drain(&rx) {
                return;
            }
            if self.docs.get(&uri).map(|d| d.seq) != Some(doc.seq) {
                continue;
            }
            let fresh = deps.fresh(&self.docs);
            self.deps.insert(uri.clone(), deps);
            if !fresh {
                continue;
            }
            self.clean(&uri);
            self.show(&uri, by_uri);
            if self.for_modules.remove(&uri)
                && let Some(n) = &mut self.refreshes
            {
                *n += 1;
                out.send(rpc([
                    ("id", Json::Str(format!("weir/inlayHint/{n}"))),
                    ("method", Json::Str("workspace/inlayHint/refresh".into())),
                ]));
            }
        }
    }
}

/// The diagnostics of `an` by the URI they are shown in, each carrying its notes and chain as
/// `relatedInformation` when `related` (the client takes it); a folded `S-Cap` also shows a hint
/// at each of its other uses (`make_use_hint`).
fn collect_diagnostics(
    an: &Analysis,
    entry_uri: &str,
    entry_path: &str,
    docs: &HashMap<String, DocEntry>,
    related: bool,
) -> BTreeMap<String, Vec<Json>> {
    let sm = an.sources();
    let mut by_uri: BTreeMap<String, Vec<Json>> = BTreeMap::new();
    by_uri.insert(entry_uri.to_string(), Vec::new());
    // Each open document's uri by its path, the first `docs` lists of each (as a scan found).
    let mut by_path: HashMap<&str, &String> = HashMap::with_capacity(docs.len());
    for (u, d) in docs {
        by_path.entry(d.path.as_str()).or_insert(u);
    }
    let uri_of = |name: &str| -> String {
        if name == entry_path {
            return entry_uri.to_string();
        }
        by_path
            .get(name)
            .map_or_else(|| path_to_uri(name), |u| (*u).clone())
    };
    // The prelude is no document: a location there has none.
    let mut lines = FileLines::new(sm);
    let mut place = |l: &Location| -> Option<(String, Json)> {
        if l.file_id == FileId::Prelude {
            return None;
        }
        let range = match lines.of(l.file_id) {
            Some(lines) => lines.loc_range(l),
            None => Lines::new("").loc_range(l),
        };
        Some((uri_of(&l.file), range))
    };
    let origin = || position_range(position(0, 0), position(0, 0));

    // What `weir check --format json` lists, the packages' own diagnostics (`weir.pkg`) included.
    let pkg = match package::Packages::of(an) {
        Ok(packages) => packages.diagnostics(an),
        Err(msg) => {
            let d = make_lsp_diag(origin(), Severity::Error, "package", &msg, Vec::new(), None);
            by_uri.entry(entry_uri.to_string()).or_default().push(d);
            Vec::new()
        }
    };
    let diags = diagnostics::reported(an, Scope::Check, &pkg);
    for d in &diags {
        let (uri, range) = place(&d.primary).unwrap_or_else(|| (entry_uri.to_string(), origin()));
        // A client that takes no related information is sent none: neither is built.
        let notes = (d.notes.iter().filter(|_| related)).map(|n| (&n.location, n.message.clone()));
        let chain = (d.chain.iter().filter(|_| related))
            .map(|l| (&l.location, format!("{}: {}", l.code.name(), l.message)));
        let info: Vec<Json> = (notes.chain(chain))
            .map(|(loc, msg)| {
                let (ruri, rrange, msg) = match place(loc) {
                    Some((ruri, rrange)) => (ruri, rrange, msg),
                    // Shown at the diagnostic itself, the message saying where it is.
                    None => (
                        uri.clone(),
                        range.clone(),
                        format!("{PRELUDE_NAME}:{}:{}: {msg}", loc.line, loc.col),
                    ),
                };
                let location = Json::obj([("uri", Json::Str(ruri)), ("range", rrange)]);
                Json::obj([("location", location), ("message", Json::Str(msg))])
            })
            .collect();
        // A folded `S-Cap`'s other uses (surface.md §12): a hint at each keeps its marker.
        if d.code == Code::Surface(SRule::Cap) {
            let location = Json::obj([("uri", Json::Str(uri.clone())), ("range", range.clone())]);
            let back = Json::obj([
                ("location", location),
                ("message", Json::Str(d.message.clone())),
            ]);
            for n in &d.notes {
                let Some((nuri, nrange)) = place(&n.location) else {
                    continue;
                };
                let back = related.then(|| back.clone()).into_iter().collect();
                let hint = make_use_hint(nrange, &n.message, &d.primary, back);
                by_uri.entry(nuri).or_default().push(hint);
            }
        }
        let lsp = make_lsp_diag(range, d.severity, d.code.name(), &d.message, info, d.tag);
        by_uri.entry(uri).or_default().push(lsp);
    }
    by_uri
}
