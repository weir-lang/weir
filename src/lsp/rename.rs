//! `textDocument/prepareRename` and `textDocument/rename`: the occurrences the navigation index
//! resolves to the declaration named at a position, rewritten in every file of the program.
//! Nothing is guessed about scopes: the rewritten program is analysed, and the rename is
//! refused unless it elaborates and resolves to the renamed declaration exactly the
//! occurrences the original resolved to it. Neither request changes what the server holds
//! but the analyses it caches for every query.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use super::cache::{Shared, analyse, analysis_of};
use super::declared::decl;
use super::protocol::path_to_uri;
use super::text::{Lines, word_at};
use super::{DocEntry, OverlayLoader, doc_file, open_at};
use crate::check::Watch;
use crate::diagnostics::{self, Scope};
use crate::json::Json;
use crate::surface::nav::Target;
use crate::surface::read::parse;
use crate::syntax::{self, FileId, ItemId, Span};
use crate::{Analysis, package, stdlib};

/// The program a rename is computed in: the document it is the analysis of (`root`: a
/// package's every module, or the document itself) and the renamed document's file in it.
struct Program {
    root: DocEntry,
    an: Arc<Analysis>,
    file: FileId,
}

/// The program a rename in `doc`, `uri`'s text, reaches: every module of its package
/// (`package::whole`) when the document is one of them on disk, so that a module's importers
/// are rewritten too, else the program the document is the entry of. `None` once `watch`
/// cancels its load.
fn program(
    uri: &str,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    shared: &Shared,
    watch: Watch<'_>,
) -> Option<Program> {
    let loader = OverlayLoader {
        docs,
        read: Mutex::default(),
    };
    let dir = Path::new(&doc.path).parent().unwrap_or(Path::new(""));
    if let Ok((entry, text)) = package::whole(dir, "rename", &loader) {
        let root = DocEntry {
            path: entry.to_string_lossy().into_owned(),
            canon: None,
            text: text.into(),
            version: None,
            seq: 0,
        };
        let (an, _) = analyse(None, &root, docs, watch).ok()?;
        if let Some(file) = an.file_named(&doc.path) {
            let an = Arc::new(an);
            return Some(Program { root, an, file });
        }
    }
    let (an, _) = analysis_of(shared, uri, doc, docs, watch)?;
    let file = doc_file(&an, &doc.path);
    Some(Program {
        root: doc.clone(),
        an,
        file,
    })
}

/// The first reason `an`'s program does not elaborate, with its place.
fn first_error(an: &Analysis) -> String {
    let first = diagnostics::collect(an, Scope::Elaboration)
        .into_iter()
        .find(diagnostics::Diagnostic::is_error);
    first.map_or_else(String::new, |d| {
        let at = &d.primary;
        format!("{}:{}: {}: {}", at.file, at.line, d.code.name(), d.message)
    })
}

/// Whether the file at `path` is std's: an embedded one, its read-only copy, or a file of a
/// package named `std` (the checkout's `std/`).
pub(super) fn in_std(path: &str) -> bool {
    stdlib::is_std(Path::new(path)) || package_of(path).is_some_and(|p| p.1 == stdlib::NAME)
}

/// The root, canonical, and the name of the package the file at `path` is in.
pub(super) fn package_of(path: &str) -> Option<(PathBuf, String)> {
    let dir = Path::new(path).parent().unwrap_or(Path::new(""));
    let site = package::site(dir).ok()??;
    Some((site.canon, site.package.name))
}

/// What a rename at a position rewrites: the identifier there, the name its declaration is
/// written with, its target, and every occurrence of the target, its declaration first, each
/// written with that name.
struct Subject {
    at: Span,
    old: String,
    target: Target,
    occurrences: Vec<Span>,
}

/// The subject of a rename at the LSP position `(line0, col0)` of `doc`, a file of `prog`, or
/// why there is none: every refusal that needs no new name.
fn subject(prog: &Program, doc: &DocEntry, line0: u32, col0: u32) -> Result<Subject, String> {
    let an = &*prog.an;
    if an.program().is_err() {
        return Err(format!(
            "the program does not elaborate, so not every name in it is resolved: {}",
            first_error(an)
        ));
    }
    let (sm, nav) = (an.sources(), an.nav());
    let name = |s: Span| sm.slice(s).map(syntax::plain_name);
    let lines = Lines::new(&doc.text);
    let offset = (lines.lsp_offset(line0, col0)).map(|o| lines.past_quote(o));
    let word = offset.map_or("", |o| word_at(&doc.text, o));
    let nothing = || match word {
        "" => "there is no name to rename at this position".to_string(),
        w => format!(
            "`{w}` names no declaration here: a keyword, a literal, a Core W label or a built-in form is not renamed"
        ),
    };
    let Some((at, target)) = offset.and_then(|o| nav.at(prog.file, o)) else {
        return Err(nothing());
    };
    let Some(declared) = nav.decl(target) else {
        return Err(format!(
            "`{word}` is built in: it has no declaration to rename"
        ));
    };
    // A use recorded where the name is not written (a `for` loop uses its iterator's `next`).
    let Some(old) = name(declared).filter(|old| name(at) == Some(old)) else {
        return Err(nothing());
    };
    let path = sm.name(declared.file);
    let package = package_of(path);
    if in_std(path) {
        return Err(format!("`{old}` is declared in std, which is read-only"));
    }
    if package.map(|p| p.0) != package_of(&doc.path).map(|p| p.0) {
        return Err(format!(
            "`{old}` is declared in {path}, outside this document's package: a dependency is read-only"
        ));
    }
    let occurrences: Vec<Span> = std::iter::once(declared).chain(nav.uses(target)).collect();
    if let Some(unwritten) = occurrences.iter().find(|s| name(**s) != Some(old)) {
        let (file, at, _) = sm.range(*unwritten);
        return Err(format!(
            "`{old}` is also named on line {} of {} by a form that does not write it, which a rename cannot rewrite",
            at.line,
            sm.name(file)
        ));
    }
    Ok(Subject {
        at,
        old: old.to_string(),
        target: target.clone(),
        occurrences,
    })
}

/// `textDocument/prepareRename` at a position of `doc`, `uri`'s text: the range of the
/// identifier there and the name to edit, or why it cannot be renamed. `None` once `watch`
/// cancels.
pub(super) fn prepare(
    uri: &str,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    shared: &Shared,
    (line0, col0): (u32, u32),
    watch: Watch<'_>,
) -> Option<Result<Json, String>> {
    let prog = program(uri, doc, docs, shared, watch)?;
    Some(subject(&prog, doc, line0, col0).map(|s| {
        Json::obj([
            (
                "range",
                Lines::new(&doc.text).offsets_range(s.at.lo, s.at.hi),
            ),
            ("placeholder", Json::Str(s.old)),
        ])
    }))
}

/// Why `new` cannot name anything in a surface file (reference.md §1.2) or a Core W one, whose
/// names may hold `__` and be raw: every occurrence is then written as `new` is, `r#name` or
/// `name`.
fn invalid_name(new: &str, surface: bool) -> Option<String> {
    let name = if surface {
        new
    } else {
        syntax::plain_name(new)
    };
    let b = name.as_bytes();
    if !b.first().is_some_and(|c| syntax::word_start(*c)) || syntax::word_end(b, 0) != b.len() {
        return Some(format!(
            "`{new}` is not an identifier: a name is ASCII letters, digits and `_`, and starts with no digit"
        ));
    }
    if new == "_" {
        return Some("`_` is the wildcard, not a name".into());
    }
    if surface && new.contains("__") {
        return Some(format!(
            "`{new}` contains `__`, which is reserved for the names Weir generates"
        ));
    }
    None
}

/// One occurrence rewritten: bytes `lo..hi` of its file become `text`, in which the new name
/// starts at byte `name`.
struct Rewrite {
    lo: u32,
    hi: u32,
    text: String,
    name: u32,
}

/// Where each of `rewrites` (in position order) starts, as an offset of the rewritten text:
/// moved by what each rewrite starting before it grows the text by.
fn moved_starts(rewrites: &[Rewrite]) -> impl Iterator<Item = u32> + '_ {
    let (mut grown, mut counted) = (0i64, 0);
    rewrites.iter().map(move |r| {
        while let Some(b) = rewrites.get(counted).filter(|b| b.lo < r.lo) {
            grown += b.text.len() as i64 - i64::from(b.hi - b.lo);
            counted += 1;
        }
        (i64::from(r.lo) + grown) as u32
    })
}

/// `text` with `rewrites` (in position order) applied.
fn rewritten(text: &str, rewrites: &[Rewrite]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut from = 0;
    for r in rewrites {
        out.push_str(&text[from..r.lo as usize]);
        out.push_str(&r.text);
        from = r.hi as usize;
    }
    out.push_str(&text[from..]);
    out
}

/// An occurrence as two analyses of one program agree to name it: its file's path and bytes.
type Place = (String, u32, u32);

/// A rename worked out and still to be verified: the edit the client would apply, the
/// documents as it would leave them, and where the subject's declaration and all its
/// occurrences would then be.
struct Plan {
    edit: Json,
    docs: HashMap<String, DocEntry>,
    root: DocEntry,
    declared: Place,
    places: BTreeSet<Place>,
}

/// The rename of `subject` to `new` in `prog`: each occurrence becomes the new name, a
/// shorthand field (`P { a }`) spelling out the name that stays
/// (`P { a: new }` for the local, `P { new: a }` for the field).
fn plan(prog: &Program, docs: &HashMap<String, DocEntry>, subject: &Subject, new: &str) -> Plan {
    let an = &*prog.an;
    let sm = an.sources();
    let old = subject.old.as_str();
    let mut by_file: BTreeMap<FileId, Vec<Span>> = BTreeMap::new();
    for occ in &subject.occurrences {
        by_file.entry(occ.file).or_default().push(*occ);
    }
    let mut changes = Vec::new();
    let mut after = docs.clone();
    let mut root = prog.root.clone();
    let mut places = BTreeMap::new();
    for (file, mut occurrences) in by_file {
        occurrences.sort_unstable_by_key(|s| s.lo);
        let (path, text) = (sm.name(file), sm.text(file).unwrap_or(""));
        let lines = Lines::new(text);
        // Only a surface file has shorthand fields.
        let tree = (an.elaboration()).map(|_| parse::parse(FileId::ENTRY, text).0);
        let rewrites: Vec<Rewrite> = (occurrences.iter())
            .map(|s| {
                let shorthand = tree
                    .as_ref()
                    .is_some_and(|t| decl::shorthand_field(t, s.lo));
                let (text, name) = match (shorthand, &subject.target) {
                    (false, _) => (new.to_string(), 0),
                    (true, Target::Field(..)) => (format!("{new}: {old}"), 0),
                    (
                        true,
                        Target::Item(_)
                        | Target::Local(_)
                        | Target::Op(..)
                        | Target::TypeParam(_)
                        | Target::Alias(_)
                        | Target::Label(_),
                    ) => (format!("{old}: {new}"), old.len() as u32 + 2),
                };
                Rewrite {
                    lo: s.lo,
                    hi: s.hi,
                    text,
                    name,
                }
            })
            .collect();
        for ((s, r), at) in occurrences
            .iter()
            .zip(&rewrites)
            .zip(moved_starts(&rewrites))
        {
            let lo = at + r.name;
            places.insert(*s, (path.to_string(), lo, lo + new.len() as u32));
        }
        let edits = (rewrites.iter())
            .map(|r| {
                Json::obj([
                    ("range", lines.offsets_range(r.lo, r.hi)),
                    ("newText", Json::Str(r.text.clone())),
                ])
            })
            .collect();
        let text: Arc<str> = rewritten(text, &rewrites).into();
        if path == root.path {
            root.text = Arc::clone(&text);
        }
        let (uri, entry) = match open_at(docs, Path::new(path)) {
            Some((uri, d)) => (uri.to_string(), DocEntry { text, ..d.clone() }),
            // A file read from disk has no version: the client edits it as it finds it.
            None => {
                let unopened = DocEntry {
                    path: path.to_string(),
                    canon: None,
                    text,
                    version: None,
                    seq: 0,
                };
                (path_to_uri(path), unopened)
            }
        };
        let version = entry.version.map_or(Json::Null, Json::Int);
        after.insert(uri.clone(), entry);
        let document = Json::obj([("uri", Json::Str(uri)), ("version", version)]);
        changes.push(Json::obj([
            ("textDocument", document),
            ("edits", Json::Arr(edits)),
        ]));
    }
    Plan {
        edit: Json::obj([("documentChanges", Json::Arr(changes))]),
        docs: after,
        root,
        declared: places[&subject.occurrences[0]].clone(),
        places: places.into_values().collect(),
    }
}

/// Whether `after`, the analysis of the program as `plan` leaves it, names what the original
/// named: it elaborates, and the declaration at the subject's declaration's place has exactly
/// the subject's occurrences. `Err` says what the rename of `old` to `new` would change.
fn verify(plan: &Plan, after: &Analysis, old: &str, new: &str) -> Result<(), String> {
    if after.program().is_err() {
        return Err(format!(
            "renaming `{old}` to `{new}` would leave a program that does not elaborate: {}",
            first_error(after)
        ));
    }
    let (sm, nav) = (after.sources(), after.nav());
    let (path, lo, hi) = &plan.declared;
    let declared = after.file_named(path).map(|file| Span {
        file,
        item: ItemId::FILE,
        lo: *lo,
        hi: *hi,
    });
    let renamed = declared.and_then(|d| {
        let declares = |t: &&Target| nav.decl(t) == Some(d);
        nav.targets_at(d).find(declares).map(|t| (d, t))
    });
    let got: BTreeSet<Place> = (renamed.into_iter())
        .flat_map(|(d, t)| std::iter::once(d).chain(nav.uses(t)))
        .map(|s| (sm.name(s.file).to_string(), s.lo, s.hi))
        .collect();
    let want = &plan.places;
    // A rewrite adds no line, so a place is on the line it was on.
    let line = |(path, lo, _): &Place| {
        let text = after.file_named(path).and_then(|f| sm.text(f));
        format!(
            "line {} of {path}",
            syntax::loc_at(text.unwrap_or(""), *lo).line
        )
    };
    let changed = format!("renaming `{old}` to `{new}` would change what a name resolves to");
    if let Some(lost) = want.difference(&got).next() {
        return Err(format!(
            "{changed}: `{new}` on {} would name another declaration",
            line(lost)
        ));
    }
    if let Some(captured) = got.difference(want).next() {
        return Err(format!(
            "{changed}: `{new}` on {} names another declaration, and would name this one",
            line(captured)
        ));
    }
    Ok(())
}

/// `textDocument/rename` to `new` at a position of `doc`, `uri`'s text: one `WorkspaceEdit`
/// whose `documentChanges` rewrite each file of the program, an open document at its version
/// and a file read from disk at none; or why the rename is refused. `None` once `watch` cancels
/// either analysis.
pub(super) fn rename(
    uri: &str,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    shared: &Shared,
    (line0, col0): (u32, u32),
    new: &str,
    watch: Watch<'_>,
) -> Option<Result<Json, String>> {
    let prog = program(uri, doc, docs, shared, watch)?;
    let subject = match subject(&prog, doc, line0, col0) {
        Ok(subject) => subject,
        Err(why) => return Some(Err(why)),
    };
    if let Some(why) = invalid_name(new, prog.an.elaboration().is_some()) {
        return Some(Err(why));
    }
    let plan = plan(&prog, docs, &subject, new);
    let (after, _) = analyse(None, &plan.root, &plan.docs, watch).ok()?;
    let verdict = verify(&plan, &after, &subject.old, new);
    Some(verdict.map(|()| plan.edit))
}
