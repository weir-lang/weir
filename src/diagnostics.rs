//! Structured diagnostics (design §9, surface.md §12): every diagnostic of an analysis as a
//! record with user-visible positions, its causal chain and its fixes, their JSON
//! (`--format json`) and their text layouts (`render`).

use std::collections::HashMap;

use crate::check::{Diag, Rule, Unguarded};
use crate::json::Json;
use crate::surface::read::ast::AttrAt;
use crate::surface::{EditFix, Names, SRule, SurfaceError, Tag, Verdict};
use crate::syntax::{
    ANSWERED, FileId, HandlerDecl, ItemId, Lockstep, Program, SourceMap, Span, Ty, rename,
};
use crate::{Analysis, Failure};

mod render;

pub use render::{Layout, WIDTH, render, split_headline};

/// The stable identifier of what a diagnostic reports: a checker rule, a surface rule, or a
/// Core W syntax error. Its name is the rule name diagnostics, corpus annotations and core.md
/// use; no second numbering exists (decision 358).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    Check(Rule),
    Surface(SRule),
    /// A package rule (package.rs): an out-of-date committed interface, or `unsafe` where the
    /// package's manifest does not allow it.
    Package(PackageRule),
    /// R-Interface at the line loading a module read by its committed entries, which are stale
    /// (`surface::LoadOptions::imports`): unlike `PackageRule::Interface`'s, no edit of the
    /// module checked mends it.
    Import,
    /// A Core W parse error (`weir check file.w` prints it as `parse error`).
    Parse,
}

impl Code {
    pub fn name(self) -> &'static str {
        match self {
            Code::Check(r) => r.name(),
            Code::Surface(r) => r.name(),
            Code::Package(r) => r.name(),
            Code::Import => PackageRule::Interface.name(),
            Code::Parse => "W-Parse",
        }
    }

    /// The code named `name`, as `name` writes it (`R-Loan`, `S-Cap`, `R-Interface`).
    pub fn from_name(name: &str) -> Option<Code> {
        (Rule::from_name(name).map(Code::Check))
            .or_else(|| SRule::from_name(name).map(Code::Surface))
            .or_else(|| PackageRule::from_name(name).map(Code::Package))
            .or_else(|| (name == "W-Parse").then_some(Code::Parse))
    }
}

/// By name: equal codes have one name (`PackageRule` has no `Hash` of its own).
impl std::hash::Hash for Code {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.name().hash(h);
    }
}

named_enum! {
    /// A rule a package adds to the checker's, judged by `crate::package`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum PackageRule {
        /// A `pub` item whose interface differs from its file's `.iface`, or a committed one the
        /// program no longer has.
        Interface => "R-Interface",
        /// A dependency's `pub fn` entry naming an effect outside the ceiling its depender's
        /// `dep` line gives it (decision 4102).
        Ceiling => "R-Ceiling",
        /// A dependency whose manifest grants `unsafe` modules, on a `dep` line without
        /// `unsafe` (decision 4103).
        UnsafeDep => "R-UnsafeDep",
        /// A package that depends on itself through its `dep` lines (decision 4106).
        DepCycle => "R-DepCycle",
        /// Two packages of one declared name in one dependency graph, whose items and `.iface`
        /// entries would share Core W names (decision 4106).
        DepName => "R-DepName",
        /// A `dep` line whose source holds no package, or a `path` dependency of a package
        /// fetched by git (decision 4106).
        DepSource => "R-DepSource",
        /// A git dependency not pinned at its revision in the root's `weir.lock`, or not
        /// fetched (decision 4101).
        Lock => "R-Lock",
    }
}

/// An error rejects the program; a warning (design decision 91) never changes its acceptance,
/// its verdicts, its elaboration or any exit code: it says that code the program wrote does
/// nothing (an arm no value reaches).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    /// As the text output (`error[…]`) and the JSON's `severity` write it.
    pub fn name(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

/// A range in the file the user wrote: 1-based lines, 1-based columns in chars, as text
/// diagnostics print them; the end is exclusive. A `.weir` program's positions are surface
/// positions (surface.md §1).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Location {
    /// The file the range is in (not serialised; `file` names it).
    pub file_id: FileId,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

/// A secondary location, as the text output's `note:` lines.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Note {
    pub location: Location,
    pub message: String,
}

/// A failure the diagnostic is caused by: for an R-Bound, each failure in the bounded unit that
/// required the missing component.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChainLink {
    pub location: Location,
    pub code: Code,
    pub message: String,
}

/// Whether a fix may be applied without asking: only when it preserves behaviour (design §9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixClass {
    MachineApplicable,
    Suggestion,
}

impl FixClass {
    pub fn name(self) -> &'static str {
        match self {
            FixClass::MachineApplicable => "machine-applicable",
            FixClass::Suggestion => "suggestion",
        }
    }
}

/// Replaces `location` with `new_text`; an empty range is an insertion.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TextEdit {
    pub location: Location,
    pub new_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fix {
    pub class: FixClass,
    pub title: String,
    pub edits: Vec<TextEdit>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    pub code: Code,
    pub severity: Severity,
    pub primary: Location,
    pub message: String,
    pub notes: Vec<Note>,
    pub chain: Vec<ChainLink>,
    /// Suggestions ranked: a linear type's canonical abort consumer first.
    pub fixes: Vec<Fix>,
    /// What an editor marks the primary range as beside its severity.
    pub tag: Option<Tag>,
}

/// Which diagnostics a command reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    /// `weir check`: parse or elaboration errors, else the check's; a rejected surface
    /// program's elaboration errors, then the check's of the items they leave unpoisoned
    /// (surface.md §1 "Errors of every phase").
    Check,
    /// `weir elaborate`: parse or elaboration errors only.
    Elaboration,
}

/// The diagnostics of `an` that `scope` reports, in the text output's order: the errors in their
/// order, each warning of the elaboration (every branch has them) before the first error at a
/// later position. `reported` with no package diagnostics.
pub fn collect(an: &Analysis, scope: Scope) -> Vec<Diagnostic> {
    reported(an, scope, &[])
}

/// What `weir check` reports for `an` in `scope`: `collect`'s diagnostics, then `packages`, the
/// packages' (`Packages::diagnostics`), which only `Scope::Check` computes and whose errors
/// reject the program as the check's do. What the CLI prints, `--format json` lists and the
/// language server publishes. Beside another error, two or more R-Interface diagnostics are one
/// line (decision 16102).
pub fn reported(an: &Analysis, scope: Scope, packages: &[Diagnostic]) -> Vec<Diagnostic> {
    let sm = an.sources();
    let errors = match (an.program(), scope) {
        (Err(Failure::Parse(e)), _) => vec![parse_error(sm, e)],
        (Err(Failure::Surface(es)), _) => {
            let mut out: Vec<Diagnostic> = es.iter().map(|e| surface(sm, e)).collect();
            if let (Scope::Check, Some((prog, report, names))) = (scope, an.rest()) {
                out.extend(checked(sm, prog, Some(names), &report.diags));
            }
            out
        }
        (Ok(_), Scope::Elaboration) => Vec::new(),
        (Ok(prog), Scope::Check) => {
            let diags = &an.report().expect("parsed").diags;
            let names = an
                .elaboration()
                .map(|e| e.names.as_ref().expect("elaborated"));
            checked(sm, prog, names, diags)
        }
    };
    let verdict = match (an.program(), scope) {
        (Err(_), _) => Verdict::LoweringFailed,
        (Ok(_), Scope::Elaboration) => Verdict::Unchecked,
        (Ok(_), Scope::Check) => checked_verdict(&errors, packages),
    };
    merged(an, errors, verdict, packages)
}

/// `reported(an, Scope::Check, packages)` of a program whose check reported nothing (a kept
/// check, `Analysis::kept`), without running it.
pub fn reported_clean(an: &Analysis, packages: &[Diagnostic]) -> Vec<Diagnostic> {
    merged(an, Vec::new(), checked_verdict(&[], packages), packages)
}

/// Whether `d` says that a committed interface is not its module's (R-Interface).
pub fn is_interface(d: &Diagnostic) -> bool {
    d.code == Code::Package(PackageRule::Interface)
}

/// `packages` as reported beside another error where `held`: its R-Interface diagnostics as one
/// line where the first is, for the program being edited will write its interfaces again.
fn held_interfaces(packages: &[Diagnostic], held: bool) -> Vec<Diagnostic> {
    let (stale, mut out): (Vec<Diagnostic>, Vec<Diagnostic>) =
        packages.iter().cloned().partition(is_interface);
    if !held || stale.len() < 2 {
        return packages.to_vec();
    }
    let files: std::collections::HashSet<_> = stale.iter().map(|d| d.primary.file_id).collect();
    let of = match files.len() {
        1 => String::new(),
        m => format!(" in {m} modules"),
    };
    let message = format!(
        "{} differences from committed `.iface` files{of}, the first here: each is reported once no other error is",
        stale.len()
    );
    out.extend(stale.into_iter().next().map(|first| Diagnostic {
        message,
        notes: Vec::new(),
        chain: Vec::new(),
        fixes: Vec::new(),
        ..first
    }));
    out
}

/// The verdict of a checked program whose check reported `errors`.
fn checked_verdict(errors: &[Diagnostic], packages: &[Diagnostic]) -> Verdict {
    match errors.is_empty() && !packages.iter().any(Diagnostic::is_error) {
        true => Verdict::Accepted,
        false => Verdict::CheckRejected,
    }
}

/// `errors` with the elaboration's warnings that `verdict` shows merged in by position, then
/// `packages`.
fn merged(
    an: &Analysis,
    errors: Vec<Diagnostic>,
    verdict: Verdict,
    packages: &[Diagnostic],
) -> Vec<Diagnostic> {
    let sm = an.sources();
    let warned = an.elaboration().map_or(&[][..], |e| &e.warnings);
    let mut warnings: Vec<Diagnostic> = (warned.iter())
        .filter(|w| w.rule.warns(verdict))
        .map(|w| Diagnostic {
            severity: Severity::Warning,
            ..surface(sm, w)
        })
        .collect();
    let at = |d: &Diagnostic| (d.primary.file_id, d.primary.line, d.primary.col);
    warnings.sort_by_key(at);
    let mut warnings = warnings.into_iter().peekable();
    let mut out = Vec::with_capacity(errors.len() + warnings.len() + packages.len());
    for e in errors {
        while let Some(w) = warnings.next_if(|w| at(w) < at(&e)) {
            out.push(w);
        }
        out.push(e);
    }
    let other = |d: &Diagnostic| d.is_error() && !is_interface(d);
    let held = out.iter().any(other) || packages.iter().any(other);
    out.extend(warnings);
    out.extend(held_interfaces(packages, held));
    out
}

/// The check's diagnostics `diags` of `prog` as reported.
fn checked(
    sm: &SourceMap,
    prog: &Program,
    names: Option<&Names>,
    diags: &[Diag],
) -> Vec<Diagnostic> {
    // Two failures the checker tells apart by a generated name (a `for` loop's iterator and its
    // `next` call's argument) read alike once renamed: one is shown.
    // The two directions of one lockstep source's length, each its own proof, are one failure,
    // shown by the one whose `requires` the checker found, if any.
    let mut sources = std::collections::HashSet::new();
    let declared: std::collections::HashSet<Span> = (diags.iter())
        .filter(|d| unequal(sm, d).is_some() && d.fact_decl(sm).is_some())
        .map(|d| d.span)
        .collect();
    let all: Vec<(Diagnostic, &Diag)> = (diags.iter())
        .filter(|d| {
            unequal(sm, d).is_none()
                || (d.fact_decl(sm).is_some() || !declared.contains(&d.span))
                    && sources.insert(d.span)
        })
        .map(|d| (check(sm, prog, names, d), d))
        .collect();
    let mut seen = std::collections::HashSet::with_capacity(all.len());
    let first: Vec<bool> = all.iter().map(|(d, _)| seen.insert(d)).collect();
    let out: Vec<(Diagnostic, &Diag)> = (all.into_iter().zip(first))
        .filter_map(|(d, first)| first.then_some(d))
        .collect();
    let out = one_requires(sm, out);
    // The W-Move diagnostics by message, which an R-Escape may restate.
    let mut moves: HashMap<&str, Vec<&Location>> = HashMap::new();
    for (m, _) in out
        .iter()
        .filter(|(m, _)| m.code == Code::Check(Rule::Move))
    {
        moves
            .entry(m.message.as_str())
            .or_default()
            .push(&m.primary);
    }
    let restated: Vec<bool> = out.iter().map(|(d, _)| restates_move(&moves, d)).collect();
    let kept: Vec<(Diagnostic, Option<(Location, String)>)> = (out.into_iter().zip(restated))
        .filter_map(|((d, c), restated)| {
            let cause = c.owned_decl(sm).map(|(at, name)| (location(sm, at), name));
            (!restated).then_some((d, cause))
        })
        .collect();
    one_cause(kept)
}

/// What a `requires` fix inserts for `atoms`: a new clause, or more atoms after the last one
/// written (`extend`).
fn requires_text(atoms: &[&str], extend: bool) -> String {
    match extend {
        true => format!(", {}", atoms.join(", ")),
        false => format!("requires {} ", atoms.join(", ")),
    }
}

/// The `requires` that discharges `d` (`Diag::fact_decl`), a lockstep source's asking for the
/// lengths' equality. None in a copy of a row-generic item, whose every span is the site
/// instantiating it: its header is not there, and the item's own report offers it.
fn requires_of(sm: &SourceMap, d: &Diag) -> Option<(Span, String, String, bool, bool)> {
    if sm.copy_note(d.span).is_some() {
        return None;
    }
    match unequal(sm, d) {
        Some(_) => d.equality_decl(sm),
        None => d.fact_decl(sm),
    }
}

/// The lockstep source whose length `d` says is not proved equal to the first's.
fn unequal<'s>(sm: &'s SourceMap, d: &Diag) -> Option<&'s Lockstep> {
    match d.rule {
        Rule::EntryFact => sm.lockstep(d.span),
        _ => None,
    }
}

/// What is said of a lockstep source whose length no fact proves equal to the first's; `write`,
/// the atom and the function (quoted) whose `requires` proves it, if one does.
fn unequal_message(sm: &SourceMap, l: &Lockstep, write: Option<(&str, &str)>) -> String {
    let [first, later] = l.places.map(|p| {
        let words: Vec<&str> = sm.slice(p?)?.split_whitespace().collect();
        Some(words.join(" ")).filter(|t| !t.is_empty() && t.chars().count() <= 40)
    });
    let (of, equal) = match (first, later) {
        (Some(a), Some(b)) => (
            format!("`{a}` and `{b}`"),
            format!("`{a}.len() == {b}.len()`"),
        ),
        _ => (
            "this source and the first".into(),
            "their `len()`s equal".into(),
        ),
    };
    let requires = write.map_or_else(String::new, |(atom, function)| {
        format!("write `requires {atom}` on {function} so its callers establish it, ")
    });
    let bind = match l.named {
        true => "",
        false => "bind a source that is no local or field with `let` and ",
    };
    let remedy = match l.arrays {
        true => "give both arrays one length".to_string(),
        false => format!(
            "{requires}{bind}run the loop under an `if` that tests it, or put `Panic` in the row and the loop halts when they differ"
        ),
    };
    format!(
        "the lengths of {of} must be equal: a lockstep `for` reads every element of each source, and no fact here proves {equal}; {remedy}"
    )
}

/// One function's `requires` fixes (`requires_of`) as one edit: each inserts at the same
/// place, so applied together they would write two clauses. The first diagnostic's fix writes
/// every distinct atom; each later one's becomes a suggestion, applied by the first. Once one
/// atom is written, each diagnostic left extends that clause with its own.
fn one_requires<'d>(
    sm: &SourceMap,
    out: Vec<(Diagnostic, &'d Diag)>,
) -> Vec<(Diagnostic, &'d Diag)> {
    let decls: Vec<_> = out.iter().map(|(_, c)| requires_of(sm, c)).collect();
    let mut atoms: HashMap<Location, Vec<&str>> = HashMap::new();
    for (at, atom, ..) in decls.iter().flatten() {
        let v = atoms.entry(location(sm, *at)).or_default();
        if !v.contains(&atom.as_str()) {
            v.push(atom);
        }
    }
    let mut first = std::collections::HashSet::new();
    let merged: Vec<Option<(String, String, bool)>> = (decls.iter())
        .map(|decl| {
            let (at, atom, function, extend, _) = decl.as_ref()?;
            let at = location(sm, *at);
            let all = &atoms[&at];
            (all.len() > 1).then(|| {
                let lead = first.insert(at);
                let text = requires_text(all, *extend);
                let title = match lead {
                    true => format!("write `requires {}` on {function}", all.join(", ")),
                    false => format!("write `requires {atom}` on {function}"),
                };
                (title, text, lead)
            })
        })
        .collect();
    (out.into_iter().zip(decls).zip(merged))
        .map(|(((mut d, c), decl), merged)| {
            if let (Some((_, atom, function, ..)), Some((title, text, lead))) = (decl, merged) {
                let own = format!("write `requires {atom}` on {function}");
                if let Some(fix) = d.fixes.iter_mut().find(|f| f.title == own) {
                    match lead {
                        true => {
                            fix.title = title;
                            fix.edits[0].new_text = text;
                        }
                        false => fix.class = FixClass::Suggestion,
                    }
                }
            }
            (d, c)
        })
        .collect()
}

/// Where one type parameter's missing `owned` causes several of the diagnostics reported
/// (`Diag::owned_decl`), each of them notes, at the parameter, how many have that cause: one
/// bound removes them all. Counted by the declaration's place in the author's text, which
/// every method of an `impl` and every module reading it shares.
fn one_cause(ds: Vec<(Diagnostic, Option<(Location, String)>)>) -> Vec<Diagnostic> {
    let mut causes: HashMap<Location, usize> = HashMap::new();
    for (at, _) in ds.iter().filter_map(|(_, c)| c.as_ref()) {
        *causes.entry(at.clone()).or_default() += 1;
    }
    (ds.into_iter())
        .map(|(mut d, c)| {
            if let Some((at, name)) = c
                && let Some(&n @ 2..) = causes.get(&at)
            {
                d.notes.push(Note {
                    location: at,
                    message: format!(
                        "{n} of the errors reported have this cause: `owned` on `{name}`, declared here, removes each"
                    ),
                });
            }
            d
        })
        .collect()
}

/// `{"diagnostics": [...]}`.
pub fn document(ds: &[Diagnostic]) -> Json {
    let ds = ds.iter().map(Diagnostic::json).collect();
    Json::obj([("diagnostics", Json::Arr(ds))])
}

impl Diagnostic {
    pub fn json(&self) -> Json {
        let notes = (self.notes.iter())
            .map(|n| located(&n.location, [("message", Json::Str(n.message.clone()))]))
            .collect();
        let chain = (self.chain.iter())
            .map(|l| {
                let fields = [
                    ("code", Json::Str(l.code.name().into())),
                    ("message", Json::Str(l.message.clone())),
                ];
                located(&l.location, fields)
            })
            .collect();
        let fixes = (self.fixes.iter())
            .map(|f| {
                let edits = (f.edits.iter())
                    .map(|e| located(&e.location, [("new_text", Json::Str(e.new_text.clone()))]))
                    .collect();
                Json::obj([
                    ("class", Json::Str(f.class.name().into())),
                    ("title", Json::Str(f.title.clone())),
                    ("edits", Json::Arr(edits)),
                ])
            })
            .collect();
        let severity = self.severity.name();
        Json::obj([
            ("code", Json::Str(self.code.name().into())),
            ("rule", Json::Str(self.code.name().into())),
            ("severity", Json::Str(severity.into())),
            ("primary", self.primary.json()),
            ("message", Json::Str(self.message.clone())),
            ("notes", Json::Arr(notes)),
            ("chain", Json::Arr(chain)),
            ("fixes", Json::Arr(fixes)),
        ])
    }

    /// Whether it rejects the program: a warning does not.
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

impl Location {
    fn json(&self) -> Json {
        Json::obj([
            ("file", Json::Str(self.file.clone())),
            ("line", Json::Int(self.line.into())),
            ("col", Json::Int(self.col.into())),
            ("end_line", Json::Int(self.end_line.into())),
            ("end_col", Json::Int(self.end_col.into())),
        ])
    }

    /// The empty range where this one starts.
    fn start(self) -> Location {
        Location {
            end_line: self.line,
            end_col: self.col,
            ..self
        }
    }

    /// The empty range where this one ends.
    fn end(self) -> Location {
        Location {
            line: self.end_line,
            col: self.end_col,
            ..self
        }
    }
}

/// `{"location": …, fields…}`.
fn located<'k>(at: &Location, fields: impl IntoIterator<Item = (&'k str, Json)>) -> Json {
    Json::obj(std::iter::once(("location", at.json())).chain(fields))
}

/// Where `span` renders, resolved through origins as `SourceMap::range` resolves it, a generated
/// read of a lockstep source at that source (`SourceMap::shown_span`). A span with no position
/// (`Span::default()`: the program as a whole, as for a missing `main`) is line 1 of the file the
/// user gave.
fn location(sm: &SourceMap, span: Span) -> Location {
    let span = sm.shown_span(span);
    if span == Span::default() {
        let file = match sm.surface() {
            true => FileId::ENTRY,
            false => FileId::USER,
        };
        return Location {
            file_id: file,
            file: sm.name(file).to_string(),
            line: 1,
            col: 1,
            end_line: 1,
            end_col: 1,
        };
    }
    let (file, start, end) = sm.range(span);
    Location {
        file_id: file,
        file: sm.name(file).to_string(),
        line: start.line,
        col: start.col,
        end_line: end.line,
        end_col: end.col,
    }
}

/// Replaces the whole text `old` of the file at `path`, which the program does not load (a
/// committed `.iface`), with `new_text`.
pub fn file_edit(path: &str, old: &str, new_text: String) -> TextEdit {
    let lines = old.split('\n').count() as u32;
    let last = old.rsplit('\n').next().unwrap_or_default();
    TextEdit {
        location: Location {
            file_id: FileId::OUTSIDE,
            file: path.to_string(),
            line: 1,
            col: 1,
            end_line: lines,
            end_col: last.chars().count() as u32 + 1,
        },
        new_text,
    }
}

pub fn bare(sm: &SourceMap, code: Code, span: Span, msg: &str) -> Diagnostic {
    Diagnostic {
        code,
        severity: Severity::Error,
        primary: location(sm, span),
        message: msg.to_string(),
        notes: Vec::new(),
        chain: Vec::new(),
        fixes: Vec::new(),
        tag: None,
    }
}

/// A Core W parse error, with the fix that rewrites its old form when it has one.
fn parse_error(sm: &SourceMap, e: &crate::syntax::ParseError) -> Diagnostic {
    let mut d = bare(sm, Code::Parse, e.span, &e.msg);
    d.fixes.extend(e.fix.as_deref().map(|f| {
        Fix {
            class: FixClass::MachineApplicable,
            title: f.title.clone(),
            edits: (f.edits.iter())
                .map(|(at, text)| TextEdit {
                    location: location(sm, *at),
                    new_text: text.clone(),
                })
                .collect(),
        }
    }));
    d
}

/// The formatter's errors `es`, which name positions of the file `sm` holds.
pub fn surface_errors(sm: &SourceMap, es: &[SurfaceError]) -> Vec<Diagnostic> {
    es.iter().map(|e| surface(sm, e)).collect()
}

fn surface(sm: &SourceMap, e: &SurfaceError) -> Diagnostic {
    let mut d = bare(sm, Code::Surface(e.rule), e.span, &e.message(sm));
    d.fixes.extend(e.fix.as_deref().map(|f| edit_fix(sm, f)));
    d.tag = e.tag;
    // An `S-Cap`'s note names a callee by its Core W name, as its message does.
    d.notes.extend(e.notes.iter().map(|(at, message)| Note {
        location: location(sm, *at),
        message: rename(sm, *at, message).into_owned(),
    }));
    d
}

/// Whether `d` says again what a W-Move of `moves` (by message) says: the R-Escape the check
/// reports for what reads through a moved value (`… depends on `x`, which has been moved or
/// destroyed`), at an expression holding the use that is W-Move (`use of moved value `x``).
/// Only W-Move is shown.
fn restates_move(moves: &HashMap<&str, Vec<&Location>>, d: &Diagnostic) -> bool {
    const GONE: &str = "`, which has been moved or destroyed";
    if d.code != Code::Check(Rule::Escape) {
        return false;
    }
    let Some((head, _)) = d.message.split_once(GONE) else {
        return false;
    };
    let Some((_, x)) = head.rsplit_once(" depends on `") else {
        return false;
    };
    let (at, of) = (&d.primary, format!("use of moved value `{x}`"));
    let inside = |l: &Location| {
        l.file_id == at.file_id
            && (at.line, at.col) <= (l.line, l.col)
            && (l.end_line, l.end_col) <= (at.end_line, at.end_col)
    };
    (moves.get(of.as_str()).into_iter().flatten()).any(|l| inside(l))
}

fn edit_fix(sm: &SourceMap, f: &EditFix) -> Fix {
    let class = match f.applicable {
        true => FixClass::MachineApplicable,
        false => FixClass::Suggestion,
    };
    let edits = (f.edits.iter())
        .map(|(at, text)| TextEdit {
            location: location(sm, *at),
            new_text: text.clone(),
        })
        .collect();
    Fix {
        class,
        title: f.title.clone(),
        edits,
    }
}

fn check(sm: &SourceMap, prog: &Program, names: Option<&Names>, d: &Diag) -> Diagnostic {
    let unequal = unequal(sm, d);
    let requires = requires_of(sm, d);
    let message = match unequal {
        Some(l) => {
            let write = requires.as_ref().map(|(_, a, f, ..)| (&**a, &**f));
            unequal_message(sm, l, write)
        }
        None => d.message(sm),
    };
    let mut out = bare(sm, Code::Check(d.rule), d.span, &message);
    out.notes = (d.notes.iter())
        .map(|n| Note {
            location: location(sm, n.span),
            message: n.message(sm),
        })
        .collect();
    // A copy of a row-generic item renders at the site instantiating it, naming its rows.
    if let Some(n) = sm.copy_note(d.span) {
        out.notes.push(Note {
            location: location(sm, d.span),
            message: rename(sm, d.span, n).into_owned(),
        });
    }
    out.chain = (d.chain().iter())
        .map(|l| ChainLink {
            location: location(sm, l.span),
            code: Code::Check(l.rule),
            message: l.message(sm),
        })
        .collect();
    if matches!(d.rule, Rule::Edge | Rule::ExplicitDrop)
        && let Some(u) = d.unguarded()
    {
        out.fixes = guards(sm, prog, names.is_some(), (d.rule, d.span), u);
    }
    // R-Bound whose constraints leave values unguarded in the callee's body: the guards there,
    // each value once per site.
    if d.rule == Rule::Bound {
        let mut seen = Vec::new();
        for l in d.chain() {
            let Some(u) = l.unguarded.as_ref() else {
                continue;
            };
            if !seen.contains(&(l.span, &u.name)) {
                seen.push((l.span, &u.name));
                out.fixes
                    .extend(guards(sm, prog, names.is_some(), (l.rule, l.span), u));
            }
        }
    }
    // R-OverflowFact whose remedy names `Panic` in the row: S-Cap's fix adding it to the row of
    // the function the trap is in. A suggestion: the message offers other remedies, and the
    // function's callers then need a `Panic` too.
    if d.rule == Rule::OverflowFact
        && out.message.contains("`Panic` in the row")
        && let Some(f) = names.and_then(|n| n.panic_row_fix(d.span.item))
    {
        out.fixes.push(Fix {
            class: FixClass::Suggestion,
            ..edit_fix(sm, f)
        });
    }
    // R-FrameAlloc clause 8: the handler whose clause's frame may nest takes the `Alloc` it comes
    // from. The note is in the clause that holds it. Each `with` of the handler then supplies one.
    if d.rule == Rule::FrameAlloc
        && let [n] = &d.notes[..]
        && let Some(f) = names.and_then(|names| names.alloc_row_fix(n.span.item))
    {
        out.fixes.push(Fix {
            class: FixClass::Suggestion,
            ..edit_fix(sm, f)
        });
    }
    if d.rule == Rule::Loan && d.shared_clears() {
        let h = (prog.handlers.iter()).find(|h| h.span.item == d.span.item);
        out.fixes
            .extend(h.and_then(|h| shared_fix(sm, names, d.span, h, None)));
    }
    // A token held across a migration: what admits it, cheapest first.
    if let Some(s) = d.supply_fix() {
        out.fixes.extend(
            s.catch
                .and_then(|call| catch_fix(sm, names.is_some(), call)),
        );
        // The checker names the handler only where `shared` would make its token portable
        // (`CapSig::shared_would_port`): never a stateless one, never past a Δ_inst cause.
        let h = (s.handler.as_ref())
            .and_then(|(h, e)| Some((prog.handlers.iter().find(|x| &x.name == h)?, e)));
        out.fixes
            .extend(h.and_then(|(h, e)| shared_fix(sm, names, d.span, h, Some(e))));
    }
    if let Some((at, text, function, default)) = d.narrow_migrates(sm) {
        let title = match default {
            // A private function's `migrates`, written or its effect's default.
            None => format!(
                "write `{text}` in the row of `{function}`: without `migrates` its bound need not admit a migrating handler"
            ),
            // A `pub` function's atom that took the opt-in from its effect's default: its
            // opposite removes the refusal where the other helps (`X portable`) may only move
            // it to the caller, so it is offered first.
            Some(o) => {
                let meets = match o {
                    crate::syntax::BoundOptIn::Migrates => "never moves the task",
                    crate::syntax::BoundOptIn::Cross => {
                        "starts each task on the thread that hands it over"
                    }
                };
                format!(
                    "declare `{text}` in the row of `{function}`, which only a handler that {meets} meets"
                )
            }
        };
        let fix = Fix {
            class: FixClass::Suggestion,
            title: rename(sm, d.span, &title).into_owned(),
            edits: vec![TextEdit {
                location: location(sm, at),
                new_text: text,
            }],
        };
        match default {
            None => out.fixes.push(fix),
            Some(_) => out.fixes.insert(0, fix),
        }
    }
    if names.is_some() {
        out.fixes.extend(dyn_fix(sm, prog, d));
    }
    let named = names.and_then(|n| n.row_use(sm, d.span));
    if let Some(u) = named {
        let row = rename(sm, d.span, &format!("`{}`", u.row)).into_owned();
        let atoms: Vec<&str> = u.atoms.iter().filter_map(|a| sm.slice(a.written)).collect();
        if let Some(first) = u.atoms.first() {
            out.notes.push(Note {
                location: location(sm, first.written),
                message: format!("row {row} is `{}`", atoms.join(", ")),
            });
        }
    }
    if let Some((at, effect)) = d.unused_cap() {
        let rest = named.and_then(|u| spell_out(sm, at, u, effect));
        out.fixes.extend(rest.or_else(|| delete_cap(sm, at)));
    }
    // R-Bound at a `pub` function's capability parameter: declare the bound it names (design
    // §3.5); machine-applicable only where that keeps every other verdict.
    if let Some((at, text, applicable)) = d.declaration(sm) {
        let name = sm.slice(at).unwrap_or_default().to_string();
        out.fixes.push(Fix {
            class: match applicable {
                true => FixClass::MachineApplicable,
                false => FixClass::Suggestion,
            },
            title: format!("declare `{text}` for `{name}`"),
            edits: vec![TextEdit {
                location: location(sm, at),
                new_text: text,
            }],
        });
    }
    // R-Loan from a type parameter's missing `owned` (`Diag::owned_bound`): a suggestion, since
    // the bound narrows what callers may pass.
    if let Some((at, text, name, bound)) = d.owned_bound(sm) {
        out.fixes.push(Fix {
            class: FixClass::Suggestion,
            title: format!("declare `{bound}`: no value of `{name}` holds a borrow"),
            edits: vec![TextEdit {
                location: location(sm, at),
                new_text: text,
            }],
        });
    }
    // R-Canon for a missing `Debug` or `Display` of the program's own type: the impl to write,
    // a help with no edit (where it goes, and its `use` lines, are the author's to place).
    if let Some(title) = d.impl_help(sm) {
        out.fixes.push(Fix {
            class: FixClass::Suggestion,
            title,
            edits: Vec::new(),
        });
    }
    // A fact a parameter's entry value would give, in a private function: its `requires`
    // (decision 12742), which moves the obligation to the function's callers. On a call cycle
    // it may leave a recursive call unproved, so it is a suggestion there; one function's
    // several are merged (`one_requires`).
    if let Some((at, atom, function, extend, recursive)) = requires {
        out.fixes.push(Fix {
            class: match recursive {
                true => FixClass::Suggestion,
                false => FixClass::MachineApplicable,
            },
            title: format!("write `requires {atom}` on {function}"),
            edits: vec![TextEdit {
                location: location(sm, at),
                new_text: requires_text(&[atom.as_str()], extend),
            }],
        });
    }
    // The rewrite the message names (`Diag::rewrite`), which preserves behaviour.
    if unequal.is_none()
        && let Some((title, edits, machine)) = d.rewrite(sm)
    {
        out.fixes.push(Fix {
            class: match machine {
                true => FixClass::MachineApplicable,
                false => FixClass::Suggestion,
            },
            title,
            edits: (edits.into_iter())
                .map(|(at, new_text)| TextEdit {
                    location: location(sm, at),
                    new_text,
                })
                .collect(),
        });
    }
    // Std is no text of the program's to edit (decision 16115).
    let std = |at: &Location| at.file_id == FileId::Prelude || at.file_id.embedded().is_some();
    if !std(&out.primary) {
        out.fixes
            .retain(|f| !f.edits.iter().any(|e| std(&e.location)));
    }
    out
}

/// R-UnusedCap at the named row `u` written at `at`: its atoms but `effect`'s in its place. None
/// where it stands for nothing else, whose name goes as an atom does.
fn spell_out(sm: &SourceMap, at: Span, u: &crate::surface::RowUse, effect: &str) -> Option<Fix> {
    let gone = u.atoms.iter().position(|a| a.effect == effect)?;
    let rest = || (u.atoms.iter().enumerate()).filter(move |&(i, _)| i != gone);
    let texts: Option<Vec<String>> = rest()
        .map(|(_, a)| {
            let after = Span {
                lo: a.name.hi,
                ..a.written
            };
            let name = a.spelled.as_deref().or_else(|| sm.slice(a.name))?;
            Some(format!("{name}{}", sm.slice(after)?))
        })
        .collect();
    let new_text = texts.filter(|t| !t.is_empty())?.join(", ");
    Some(Fix {
        class: match rest().all(|(_, a)| a.spelled.is_some()) {
            true => FixClass::MachineApplicable,
            false => FixClass::Suggestion,
        },
        title: format!("write the rest of `{}`: `{new_text}`", sm.slice(at)?),
        edits: vec![TextEdit {
            location: location(sm, at),
            new_text,
        }],
    })
}

/// R-UnusedCap: delete the unused capability parameter `at`, a Core W `c: E` of a `[…]` list
/// or a surface row atom of a `with …` row, with the comma that joins it to its neighbour;
/// the brackets (Core W) or the `with` (surface) too when it is the only one. Deleting what
/// the code never uses keeps every behaviour, so it is machine-applicable; a `pub fn`'s
/// interface narrows, which `weir interface --bless` records.
fn delete_cap(sm: &SourceMap, at: Span) -> Option<Fix> {
    let text = sm.text(at.file)?;
    let name = sm.slice(at)?.to_string();
    let (lo, hi) = (sm.offset(at) as usize, sm.offset(at) as usize + name.len());
    let bytes = text.as_bytes();
    let skip_ws_right = |mut i: usize| {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        i
    };
    let skip_ws_left = |mut i: usize| {
        while i > 0 && bytes[i - 1].is_ascii_whitespace() {
            i -= 1;
        }
        i
    };
    let (right, left) = (skip_ws_right(hi), skip_ws_left(lo));
    let (from, to) = if bytes.get(right) == Some(&b',') {
        (lo, skip_ws_right(right + 1))
    } else if left > 0 && bytes[left - 1] == b',' {
        (left - 1, hi)
    } else if left > 0 && bytes[left - 1] == b'[' && bytes.get(right) == Some(&b']') {
        (left - 1, right + 1)
    } else if text[..left].ends_with("with") {
        (skip_ws_left(left - "with".len()), hi)
    } else {
        return None;
    };
    let span = Span {
        file: at.file,
        item: ItemId::FILE,
        lo: from as u32,
        hi: to as u32,
    };
    Some(Fix {
        class: FixClass::MachineApplicable,
        title: format!("delete the unused `{name}`"),
        edits: vec![TextEdit {
            location: location(sm, span),
            new_text: String::new(),
        }],
    })
}

/// W-FnValue, R-Escape: the written `fn(…) -> …` type a surface program gives a value a closure
/// chosen at run time, stored or returned becomes a boxed closure's, `Box<dyn Fn(…) -> …>`
/// (`dyn FnMut` for a returned one: its caller owns the box, so it may write what it
/// captures). The closure literals it receives are then boxed with the `Alloc` `new` would
/// take. Machine-applicable for a returned closure in a function with an `Alloc`, the one
/// rewrite that only boxes literals; a `let` or a field may also receive a callback, which no
/// box holds, so those are suggestions. A returned `fn` type's row is the closure's, so a
/// function written `-> fn() -> T with Alloc` has no row of its own: the suggestion moves the
/// row out to the function, `-> Box<dyn FnMut() -> T> with Alloc`. A type binding regions, or
/// with a limit (`within`) or `portable`, has no `dyn` form.
fn dyn_fix(sm: &SourceMap, prog: &Program, d: &Diag) -> Option<Fix> {
    let site = d.dyn_site()?;
    let rest = sm.slice(site)?.strip_prefix("fn")?;
    let mut words = rest.split(|c: char| !c.is_alphanumeric() && c != '_');
    if !rest.trim_start().starts_with('(') || words.any(|w| w == "within" || w == "portable") {
        return None;
    }
    let returned = d.rule == Rule::Escape;
    let f = if returned { "FnMut" } else { "Fn" };
    let caps = (prog.fns.iter())
        .find(|f| f.span.item == d.span.item)
        .map_or(&[][..], |f| &f.caps[..]);
    let alloc = caps.iter().any(|c| c.effect == "Alloc");
    let (new_text, class) = match top_level_row(rest) {
        Some((sig, row)) if returned && caps.is_empty() => (
            format!("Box<dyn {f}{}> {row}", sig.trim_end()),
            FixClass::Suggestion,
        ),
        _ if returned && alloc => (format!("Box<dyn {f}{rest}>"), FixClass::MachineApplicable),
        _ => (format!("Box<dyn {f}{rest}>"), FixClass::Suggestion),
    };
    Some(Fix {
        class,
        title: format!("give it a boxed closure's type, `Box<dyn {f}(…)>`"),
        edits: vec![TextEdit {
            location: location(sm, site),
            new_text,
        }],
    })
}

/// `(…) -> T with row` split before its `with`, outside any brackets.
fn top_level_row(sig: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, c) in sig.char_indices() {
        match c {
            '(' | '<' | '[' | '{' => depth += 1,
            ')' | '>' | ']' | '}' if !sig[..i].ends_with('-') => depth -= 1,
            _ if depth == 0 && sig[i..].starts_with("with") => {
                let before = sig[..i].chars().next_back();
                let after = sig[i + 4..].chars().next();
                if before.is_some_and(char::is_whitespace) && after.is_some_and(char::is_whitespace)
                {
                    return Some((&sig[..i], &sig[i..]));
                }
            }
            _ => {}
        }
    }
    None
}

/// Adding `shared` to handler `h`'s attributes. R-Loan clause 9: an exclusive clause's S edge
/// through an outer capability, cleared by it (the checker records when no exclusive borrow of
/// `self` keeps it failing); only monitors read a receiver's mode, so no run changes, and the
/// fix is machine-applicable. With `effect`, R-Migrate: `h`, a handler with fields, serves a
/// token held across a migration, which `shared` makes portable when its state is and its
/// clauses write it only through synchronised cells (R-ShareCap), a suggestion whose title shows the surface form
/// (`handler H(…): shared for E { … }`; `for E: shared` does not parse). `at` is the site
/// names are read at. In a surface program the attributes follow the name, at the point its
/// elaboration recorded (an `impl` elaborated to a handler has no attribute position and gets
/// none); in Core W they precede the `{` that opens the body, which its parse recorded.
fn shared_fix(
    sm: &SourceMap,
    names: Option<&Names>,
    at: Span,
    h: &HandlerDecl,
    effect: Option<&String>,
) -> Option<Fix> {
    let (edit, new_text) = match names {
        Some(names) => match names.handler_attr_at(&h.name)? {
            AttrAt::After(at) => (at, " shared"),
            AttrAt::BeforeFor(at) => (at, ": shared "),
        },
        None => {
            let lo = sm.offset(h.open);
            let at = Span {
                file: h.open.file,
                item: ItemId::FILE,
                lo,
                hi: lo,
            };
            let text = sm.text(at.file)?;
            let spaced = text[..lo as usize].ends_with(char::is_whitespace);
            (at, if spaced { "shared " } else { " shared " })
        }
    };
    // std is not the program's to edit.
    if edit.file.embedded().is_some() {
        return None;
    }
    let name = rename(sm, at, &h.name);
    let (class, title) = match effect {
        None => (
            FixClass::MachineApplicable,
            format!("make `{name}` a `shared` handler"),
        ),
        Some(e) if names.is_some() => {
            let fields = if h.fields.is_empty() { "" } else { "(…)" };
            let e = rename(sm, at, e);
            (
                FixClass::Suggestion,
                format!(
                    "declare `{name}` `shared`, which makes its token portable: `handler {name}{fields}: shared for {e} {{ … }}`"
                ),
            )
        }
        Some(_) => (
            FixClass::Suggestion,
            format!("make `{name}` a `shared` handler, which makes its token portable"),
        ),
    };
    Some(Fix {
        class,
        title,
        edits: vec![TextEdit {
            location: location(sm, edit).start(),
            new_text: new_text.into(),
        }],
    })
}

/// R-Bound at call `call`, whose `Throw` capability the callee holds across a migration:
/// wrapping the call in `std::result::catch(|| …)`, whose handler is `shared` and its token
/// portable, supplies a `Throw` it may hold; the call then answers a `Result`. A surface file
/// that does not import `catch` gains `use std::result::{catch};` before its first `use` (or its
/// first line that is no comment). A suggestion: the error no longer propagates.
fn catch_fix(sm: &SourceMap, surface: bool, call: Span) -> Option<Fix> {
    if !surface {
        return None;
    }
    let text = sm.text(call.file)?;
    let at = location(sm, call);
    let mut edits = Vec::new();
    let imported = (text.lines())
        .any(|l| l.trim_start().starts_with("use std::result") && l.contains("catch"));
    if !imported {
        let mut off = 0;
        let mut first = None;
        for l in text.split_inclusive('\n') {
            let t = l.trim_start();
            if t.starts_with("use ") {
                first = Some(off);
                break;
            }
            if first.is_none() && !t.is_empty() && !t.starts_with("//") {
                first = Some(off);
            }
            off += l.len();
        }
        let lo = first.unwrap_or(0) as u32;
        let span = Span {
            file: call.file,
            item: ItemId::FILE,
            lo,
            hi: lo,
        };
        edits.push(TextEdit {
            location: location(sm, span),
            new_text: "use std::result::{catch};\n".into(),
        });
    }
    edits.push(TextEdit {
        location: at.clone().start(),
        new_text: "catch(|| ".into(),
    });
    edits.push(TextEdit {
        location: at.end(),
        new_text: ")".into(),
    });
    // The call's own position leads, where the text output prints the fix.
    edits.rotate_left(usize::from(!imported));
    Some(Fix {
        class: FixClass::Suggestion,
        title: "wrap the call in `std::result::catch(|| …)`, whose `Throw` is portable".into(),
        edits,
    })
}

/// R-Edge, W-ExplicitDrop (and an R-Bound whose cause is one in the callee's body): guard the
/// aborting expression at `span` with an `on_abort` block consuming the unguarded value `u`.
/// In a Core W file a linear type's canonical abort consumer comes first (design §5.5); a
/// surface file guards such a value implicitly (surface.md §9.6), so it is offered none. Every
/// guard picks a cleanup policy, so each is a suggestion.
fn guards(
    sm: &SourceMap,
    prog: &Program,
    surface: bool,
    (rule, span): (Rule, Span),
    u: &Unguarded,
) -> Vec<Fix> {
    // Pending values (`<…>`), referents and fields have no name a guard could consume, nor has
    // the caller an answering clause holds (surface.md §3).
    if !u.var || surface && u.name.starts_with(ANSWERED) {
        return Vec::new();
    }
    // A pattern binder's elaborated name (`t__p1`) reads as the author wrote it (`t`).
    let x = rename(sm, span, &u.name);
    let at = location(sm, span).end();
    let guard = |title: String, new_text: String| Fix {
        class: FixClass::Suggestion,
        title,
        edits: vec![TextEdit {
            location: at.clone(),
            new_text,
        }],
    };
    let mut out = Vec::new();
    let canonical = match &u.ty {
        Ty::Named(n, ..) if rule == Rule::Edge && !surface => (prog.structs.iter())
            .find(|s| &s.name == n)
            .and_then(|s| s.on_abort.as_deref()),
        _ => None,
    };
    if let Some(g) = canonical {
        // Core W's shorthand runs the canonical consumer with capabilities resolved at the
        // guard (R-OnAbort clause 5).
        let title = format!("guard `{x}` with its canonical abort consumer `{g}`");
        out.push(guard(title, format!(" on_abort {x}")));
    }
    let consume = if rule == Rule::Edge {
        "discard"
    } else {
        "destroy"
    };
    out.push(guard(
        format!("guard `{x}` with `{consume} {x}` if this aborts"),
        format!(" on_abort {{ {consume} {x} }}"),
    ));
    out
}
