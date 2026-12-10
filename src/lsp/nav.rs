//! Navigation (definition, references, document highlight): from the navigation index of the
//! document's current analysis when it covers the document, else from the last covering
//! snapshot's, its positions mapped through the edit between the two texts. References also
//! read the analyses of the open documents importing the declaring file.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::cache::{Shared, analysis_of, lock};
use super::protocol::path_to_uri;
use super::text::{Edit, FileLines, Lines};
use super::{DocEntry, NavAsk, doc_file, open_at};
use crate::Analysis;
use crate::check::Watch;
use crate::json::Json;
use crate::surface::nav::{Nav, Target};
use crate::syntax::{FileId, Span};

/// `nav` on `an`, the analysis of `doc`, `uri`'s text: from its navigation index when that
/// covers the document, else from the last covering snapshot's, its positions mapped through the
/// edit between the two texts. References also list what each open document importing the
/// declaring file resolves to the same declaration: with `watch`, their analyses are built here
/// when no thread has, and the answer is `None` once `watch` cancels; without, it is `None`
/// when one is not built.
pub(super) fn navigate(
    nav: NavAsk,
    an: &Analysis,
    doc: &DocEntry,
    uri: &str,
    docs: &HashMap<String, DocEntry>,
    shared: &Shared,
    watch: Option<Watch<'_>>,
) -> Option<Json> {
    let file = doc_file(an, &doc.path);
    let (index, edit) = if an.nav().covers(file) {
        (Arc::clone(an.nav()), None)
    } else {
        let Some((index, edit)) = lock(shared).covering(uri, &doc.text) else {
            return Some(Json::Null);
        };
        (index, Some(edit))
    };
    let dn = DocNav {
        an,
        file,
        lines: Lines::new(&doc.text),
        others: RefCell::new(FileLines::new(an.sources())),
        nav: &index,
        edit,
    };
    Some(match nav {
        NavAsk::Definition(l, c) => definition_on(&dn, l, c),
        NavAsk::References(l, c, decl) => {
            let importers = Importers {
                uri,
                docs,
                shared,
                watch,
            };
            references_on(&dn, l, c, decl, &importers)?
        }
        NavAsk::Highlight(l, c) => highlight_on(&dn, l, c),
    })
}

/// Where references look past the document's own program: the open documents other than it
/// (`uri`) that import a file, as `docs` has them, by the analyses the threads share (`shared`),
/// built here when `watch` is given.
struct Importers<'a> {
    uri: &'a str,
    docs: &'a HashMap<String, DocEntry>,
    shared: &'a Shared,
    watch: Option<Watch<'a>>,
}

impl Importers<'_> {
    /// The analyses of the open documents other than this one whose last published analysis
    /// loaded the file at `path` (`Published::importers`): each one a thread built, else, given
    /// a watch, one built here or waited for, `None` once it cancels; without, `None` when one
    /// is not built.
    fn of(&self, path: &str) -> Option<Vec<Arc<Analysis>>> {
        let path = Path::new(path);
        let open = open_at(self.docs, path).map(|(u, _)| u);
        let importers = lock(self.shared).importers(path, open);
        (importers.iter())
            .filter(|u| *u != self.uri)
            .filter_map(|u| Some((u.as_str(), self.docs.get(u)?)))
            .map(|(u, doc)| {
                let built = match self.watch {
                    Some(watch) => analysis_of(self.shared, u, doc, self.docs, watch),
                    None => lock(self.shared).current(u, doc, self.docs),
                };
                built.map(|(an, _)| an)
            })
            .collect()
    }
}

/// A document's navigation as a query sees it: the index of its current analysis when that
/// covers the document, else the last covering snapshot's, with positions mapped through the
/// edit between the two texts. Spans of other files are never mapped.
struct DocNav<'a> {
    an: &'a Analysis,
    file: FileId,
    lines: Lines<'a>,
    /// The lines of each other file a location is converted in.
    others: RefCell<FileLines<'a>>,
    nav: &'a Nav,
    edit: Option<Edit>,
}

impl DocNav<'_> {
    /// The target of the identifier at byte `offset` of the current text, or of the one ending
    /// there.
    fn target_at(&self, offset: u32) -> Option<Target> {
        let offset = match self.edit {
            Some(e) => e.map_offset(offset, false)?,
            None => offset,
        };
        self.nav.target_at(self.file, offset).cloned()
    }

    /// `span` of the index, in the current text; `None` when an edit removed it.
    fn current(&self, span: Span) -> Option<Span> {
        match self.edit {
            Some(e) if span.file == self.file => e.map_span(span, true),
            _ => Some(span),
        }
    }

    /// The declaring identifier of `target`, in the current text.
    fn decl(&self, target: &Target) -> Option<Span> {
        self.nav.decl(target).and_then(|d| self.current(d))
    }

    /// The target of the identifier at the LSP position `(line0, col0)`.
    fn target(&self, line0: u32, col0: u32) -> Option<Target> {
        let offset = self.lines.lsp_offset(line0, col0)?;
        self.target_at(self.lines.past_quote(offset))
    }

    /// The identifier at the position and every occurrence of its target, its declaration first
    /// when `include_decl`; `None` when the position names no target.
    fn occurrences(&self, line0: u32, col0: u32, include_decl: bool) -> Option<Vec<Span>> {
        let target = self.target(line0, col0)?;
        Some(occurrences_of(self.nav, &target, include_decl, |s| {
            self.current(s)
        }))
    }

    /// The LSP location of `span`, a span of the current text or of another file.
    fn location(&self, span: Span) -> Option<Json> {
        let range = if span.file == self.file {
            self.lines.span_range(span)?
        } else {
            self.others.borrow_mut().of(span.file)?.span_range(span)?
        };
        Some(location(self.an.sources().name(span.file), range))
    }
}

/// Every occurrence of `target` in `nav`, its declaration first when `include_decl`, each as
/// `current` maps it. An item's occurrences include those of each alias a `use` binds it by.
fn occurrences_of(
    nav: &Nav,
    target: &Target,
    include_decl: bool,
    current: impl Fn(Span) -> Option<Span>,
) -> Vec<Span> {
    let mut spans = Vec::new();
    if include_decl {
        spans.extend(nav.decl(target).and_then(&current));
    }
    spans.extend(nav.uses(target).filter_map(&current));
    for alias in nav.aliases_of(target) {
        spans.extend(nav.decl(&alias).and_then(&current));
        spans.extend(nav.uses(&alias).filter_map(&current));
    }
    spans
}

/// The LSP location of `range` in the file at `path`.
fn location(path: &str, range: Json) -> Json {
    Json::obj([("uri", Json::Str(path_to_uri(path))), ("range", range)])
}

/// The user file of `an` at `path`: named so, else the one with the same canonical path, whose
/// files are canonicalised only then.
fn file_at(an: &Analysis, path: &str) -> Option<FileId> {
    an.file_named(path).or_else(|| {
        let canon = std::fs::canonicalize(path).ok()?;
        (an.user_files())
            .find(|(_, name)| std::fs::canonicalize(name).is_ok_and(|c| c == canon))
            .map(|(file, _)| file)
    })
}

/// The target `an`, the analysis of another program, declares by the identifier `decl` of the
/// file at `path`: the same declaration, as that program names it.
fn declared_in<'a>(an: &'a Analysis, path: &str, decl: Span) -> Option<&'a Target> {
    let at = Span {
        file: file_at(an, path)?,
        ..decl
    };
    let nav = an.nav();
    nav.targets_at(at).find(|t| nav.decl(t) == Some(at))
}

/// The name the document's own analysis gives a file another program names `theirs`: its own
/// name for the file with the same canonical path when it has one, so one file is listed by one
/// path. Its files' canonical paths are read once, when a name is not its own.
struct OwnNames<'a> {
    an: &'a Analysis,
    canon: OnceCell<Vec<(PathBuf, &'a str)>>,
}

impl<'a> OwnNames<'a> {
    fn name<'s>(&'s self, theirs: &'s str) -> &'s str
    where
        'a: 's,
    {
        if self.an.file_named(theirs).is_some() {
            return theirs;
        }
        let Ok(canon) = std::fs::canonicalize(theirs) else {
            return theirs;
        };
        let own = self.canon.get_or_init(|| {
            (self.an.user_files())
                .filter_map(|(_, name)| Some((std::fs::canonicalize(name).ok()?, name)))
                .collect()
        });
        own.iter()
            .find(|(c, _)| *c == canon)
            .map_or(theirs, |(_, name)| name)
    }
}

/// The declaration of the identifier at the position: through an item's alias, the item's.
fn definition_on(nav: &DocNav, line0: u32, col0: u32) -> Json {
    (nav.target(line0, col0))
        .and_then(|t| nav.decl(nav.nav.through_alias(&t)).or_else(|| nav.decl(&t)))
        .and_then(|d| nav.location(d))
        .unwrap_or(Json::Null)
}

/// Every occurrence of the identifier at the position's target, the declaration first when
/// `include_decl`, then those each open importer of the declaring file resolves to the same
/// declaration, each place once, by the document's own name for its file; `None` when an
/// importer's analysis is not had (`Importers::of`).
fn references_on(
    nav: &DocNav,
    line0: u32,
    col0: u32,
    include_decl: bool,
    importers: &Importers,
) -> Option<Json> {
    let Some(target) = nav.target(line0, col0) else {
        return Some(Json::Arr(Vec::new()));
    };
    let sm = nav.an.sources();
    let decl = nav.decl(&target);
    let declaring = decl.map(|d| sm.name(d.file));
    let analyses = match declaring {
        Some(path) => importers.of(path)?,
        None => Vec::new(),
    };
    let own = OwnNames {
        an: nav.an,
        canon: OnceCell::new(),
    };
    let mut seen: HashSet<(&str, u32, u32)> = HashSet::new();
    let mut found = Vec::new();
    for s in occurrences_of(nav.nav, &target, include_decl, |s| nav.current(s)) {
        if seen.insert((sm.name(s.file), s.lo, s.hi)) {
            found.extend(nav.location(s));
        }
    }
    let (Some(decl), Some(declaring)) = (decl, declaring) else {
        return Some(Json::Arr(found));
    };
    for an in &analyses {
        let Some(theirs) = declared_in(an, declaring, decl) else {
            continue;
        };
        let (sm, mut lines) = (an.sources(), FileLines::new(an.sources()));
        let mut names: HashMap<FileId, &str> = HashMap::new();
        for s in occurrences_of(an.nav(), theirs, include_decl, Some) {
            let path = *names
                .entry(s.file)
                .or_insert_with(|| own.name(sm.name(s.file)));
            if seen.insert((path, s.lo, s.hi))
                && let Some(range) = lines.of(s.file).and_then(|l| l.span_range(s))
            {
                found.push(location(path, range));
            }
        }
    }
    Some(Json::Arr(found))
}

/// The occurrences of the identifier at the position in its own document, as document
/// highlights (kind `Text`).
fn highlight_on(nav: &DocNav, line0: u32, col0: u32) -> Json {
    let spans = nav.occurrences(line0, col0, true).unwrap_or_default();
    Json::Arr(
        spans
            .into_iter()
            .filter(|s| s.file == nav.file)
            .filter_map(|s| nav.lines.span_range(s))
            .map(|range| Json::obj([("range", range), ("kind", Json::Int(1))]))
            .collect(),
    )
}
