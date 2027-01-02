//! What a program's own files write that does nothing (design decision 91, surface.md §12):
//! a binder nothing reads (`S-UnusedVar`), an import nothing names (`S-UnusedImport`), a
//! handler field declared `mut` that nothing writes (`S-UnusedMut`), a private item no root
//! reaches (`S-UnusedItem`). Lowering records the uses as it resolves names (`Uses`), dense bits
//! by binder and import ids owned by the lowering run; `judge` turns them into `Unused`
//! warnings, and `Unused::warning` into the report, at the lowering's end.

use super::super::{EditFix, SRule, SurfaceError, Tag, read::ast};
use crate::syntax::{FileId, Require, SourceMap, Span, Ty};

/// A set of dense ids, a bit each.
#[derive(Clone, Default)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn insert(&mut self, i: u32) {
        let w = (i / 64) as usize;
        if w >= self.0.len() {
            self.0.resize(w + 1, 0);
        }
        self.0[w] |= 1 << (i % 64);
    }

    pub fn remove(&mut self, i: u32) {
        if let Some(w) = self.0.get_mut((i / 64) as usize) {
            *w &= !(1 << (i % 64));
        }
    }

    pub fn contains(&self, i: u32) -> bool {
        (self.0.get((i / 64) as usize)).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }

    /// Clears every id from `n` on.
    pub fn truncate(&mut self, n: u32) {
        // A word `n` starts is cleared whole here, then dropped by the truncation.
        if let Some(last) = self.0.get_mut((n / 64) as usize) {
            *last &= (1 << (n % 64)) - 1;
        }
        self.0.truncate(n.div_ceil(64) as usize);
    }
}

/// A binder of a judged file, as lowering bound it: a binder lowered twice (an arm in two
/// leaves, a peek) has an id per binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinderId(u32);

/// A name a `use` of a judged file binds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportId(u32);

/// One name a `use` binds: the identifier it binds (`g` in `{f as g}`, `fs` in `use std::fs;`),
/// the name as written (`f as g`), and the whole `use`.
pub struct Import {
    pub bound: Span,
    pub written: Span,
    pub statement: Span,
}

/// The uses lowering records of what the judged files bind: the program's own files, never
/// std's, which is judged when it is checked itself.
#[derive(Default)]
pub struct Uses {
    /// Per `FileId::User` index: whether its code is judged.
    judged: Vec<bool>,
    binders: Vec<Span>,
    read: Bits,
    /// Each whole assignment of a judged binder, by its id: the names a rename rewrites too.
    writes: Vec<(u32, Span)>,
    /// The binders written as a struct pattern's shorthand field (`x` in `S { x }`): a rename
    /// names the field too.
    shorthands: Vec<Span>,
    /// Binders of one name in two alternatives of one or-pattern: one variable.
    alike: Vec<(Span, Span)>,
    /// The names a fact's constant part writes where module scope cannot read them (`a` of
    /// `requires b < a * N`), S-Name's: the parameter each names is not also unused.
    spoken: Vec<(Span, String)>,
    /// The `const`s the body being lowered names in what its elaboration does not (`match_const`).
    matched: Vec<String>,
    imports: Vec<Import>,
    imported: Bits,
    /// The `match`es an `Option::map` may stand for (`Unused::Map`).
    maps: Vec<Unused>,
}

impl Uses {
    /// Judges `file`'s code.
    pub fn judge(&mut self, file: FileId) {
        if let FileId::User(k) = file {
            let k = k as usize;
            if k >= self.judged.len() {
                self.judged.resize(k + 1, false);
            }
            self.judged[k] = true;
        }
    }

    pub fn judged(&self, file: FileId) -> bool {
        matches!(file, FileId::User(k) if self.judged.get(k as usize) == Some(&true))
    }

    /// A `match` an `Option::map` may stand for.
    pub fn map(&mut self, m: Unused) {
        self.maps.push(m);
    }

    /// Appends to `out` each `match` an `Option::map` stands for, its text read from `sm`: a
    /// body with a `?`, which leaves the function and not a closure, is none.
    pub fn maps(self, sm: &SourceMap, out: &mut Vec<Unused>) {
        let stays = |m: &Unused| match m {
            Unused::Map { body, .. } => {
                (sm.slice(body.arm)).is_some_and(|t| !t.replace("??", "").contains('?'))
            }
            _ => true,
        };
        out.extend(self.maps.into_iter().filter(stays));
    }

    /// A binder written at `at`.
    pub fn bind(&mut self, at: Span) -> BinderId {
        self.binders.push(at);
        BinderId(self.binders.len() as u32 - 1)
    }

    pub fn read(&mut self, b: BinderId) {
        self.read.insert(b.0);
    }

    pub fn is_read(&self, b: BinderId) -> bool {
        self.read.contains(b.0)
    }

    /// `b` assigned whole at `at`: a write, not a read, unless it was read before (`was_read`).
    pub fn assign(&mut self, b: BinderId, at: Span, was_read: bool) {
        self.writes.push((b.0, at));
        if !was_read {
            self.read.remove(b.0);
        }
    }

    /// How many binders are bound: what a trial lowering rolls back to.
    pub fn binders_mark(&self) -> u32 {
        self.binders.len() as u32
    }

    /// Forgets the binders bound since `mark`; a use of an earlier one stays.
    pub fn rollback(&mut self, mark: u32) {
        self.binders.truncate(mark as usize);
        self.read.truncate(mark);
        self.writes.retain(|&(b, _)| b < mark);
    }

    /// Counts the binders bound since `mark` as read: a failed body's, whose reads may not have
    /// been lowered.
    pub fn exempt_since(&mut self, mark: u32) {
        for b in mark..self.binders.len() as u32 {
            self.read.insert(b);
        }
    }

    pub fn import(&mut self, i: Import) -> ImportId {
        self.imports.push(i);
        ImportId(self.imports.len() as u32 - 1)
    }

    pub fn use_import(&mut self, i: ImportId) {
        self.imported.insert(i.0);
    }

    pub fn is_imported(&self, i: ImportId) -> bool {
        self.imported.contains(i.0)
    }

    /// Records what pattern `p`'s shape says of its binders, a `match` arm's or an `ensures`
    /// guard's: each struct pattern's shorthand field (`x` in `S { x }`, which names the field),
    /// and each name bound in two alternatives of an or-pattern, one variable.
    pub fn shape(&mut self, p: &ast::Pattern) {
        match p {
            ast::Pattern::Struct { fields, .. } => {
                for (field, q) in fields {
                    if let ast::Pattern::Binder(id) = q
                        && id.span == field.span
                    {
                        self.shorthand(id.span);
                    }
                    self.shape(q);
                }
            }
            ast::Pattern::Or(alts, _) => {
                let mut first = Vec::new();
                alts[0].binders(&mut first);
                for alt in &alts[1..] {
                    let mut these = Vec::new();
                    alt.binders(&mut these);
                    for b in these {
                        if let Some(a) = first.iter().find(|a| a.name == b.name) {
                            self.alike(a.span, b.span);
                        }
                    }
                }
                alts.iter().for_each(|a| self.shape(a));
            }
            ast::Pattern::At(_, q, _) | ast::Pattern::Ref(q, _) => self.shape(q),
            ast::Pattern::Variant { args, .. } => {
                args.iter().flatten().for_each(|a| self.shape(a));
            }
            ast::Pattern::Tuple(qs, _) | ast::Pattern::Array(qs, _) => {
                qs.iter().for_each(|q| self.shape(q));
            }
            ast::Pattern::Binder(_)
            | ast::Pattern::Wildcard(_)
            | ast::Pattern::Int(..)
            | ast::Pattern::Char(..)
            | ast::Pattern::Bool(..)
            | ast::Pattern::Str(..)
            | ast::Pattern::ByteStr(..)
            | ast::Pattern::Range { .. }
            | ast::Pattern::Reflect { .. }
            | ast::Pattern::Segment { .. }
            | ast::Pattern::Rest(..) => {}
        }
    }

    /// The binder at `at` is a struct pattern's shorthand field.
    pub fn shorthand(&mut self, at: Span) {
        if self.judged(at.file) {
            self.shorthands.push(at);
        }
    }

    /// `const` `core` is named where its value alone, or its length, is in the lowered body: in a
    /// pattern, as a variant that holds nothing, or in `XS.len()`.
    pub fn match_const(&mut self, core: &str) {
        self.matched.push(core.to_string());
    }

    /// The `const`s so named since the last call.
    pub fn take_matched(&mut self) -> Vec<String> {
        std::mem::take(&mut self.matched)
    }

    /// A fact's constant part writes `name` at `at`, where module scope cannot read it.
    pub fn spoken(&mut self, at: Span, name: &str) {
        if self.judged(at.file) {
            self.spoken.push((at, name.to_string()));
        }
    }

    /// The names `spoken` records within `within`.
    pub fn spoken_in(&self, within: Span) -> impl Iterator<Item = &str> {
        (self.spoken.iter())
            .filter(move |(at, _)| {
                at.file == within.file && within.lo <= at.lo && at.hi <= within.hi
            })
            .map(|(_, name)| name.as_str())
    }

    /// The binders at `a` and `b` bind one name in two alternatives of one or-pattern.
    pub fn alike(&mut self, a: Span, b: Span) {
        if self.judged(a.file) {
            self.alike.push((a, b));
        }
    }
}

/// What kind of item `S-UnusedItem` names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Function,
    Method,
    Const,
    Struct,
    Enum,
    Handler,
    Trait,
    Effect,
}

impl ItemKind {
    fn name(self) -> &'static str {
        match self {
            ItemKind::Function => "function",
            ItemKind::Method => "method",
            ItemKind::Const => "const",
            ItemKind::Struct => "struct",
            ItemKind::Enum => "enum",
            ItemKind::Handler => "handler",
            ItemKind::Trait => "trait",
            ItemKind::Effect => "effect",
        }
    }
}

/// Where the `Option` a `match` takes apart stands in the text: after an `if let`'s pattern and
/// before its block, or from the `match` to its first arm.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum MapHead {
    IfLet(Span),
    Match(Span),
}

/// What a `Some` arm answers: the call `Some(e)`, the arm's body, and that body again where it is
/// a block with statements before the call.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MapBody {
    pub block: Option<Span>,
    pub arm: Span,
    pub call: Span,
}

/// Code that does nothing, or that std has a name for (`Map`), with the span an editor marks
/// and, where the edit is mechanical, the fix.
#[derive(Clone, Debug, PartialEq)]
pub enum Unused {
    /// A `let`, parameter, pattern, closure, `for` or `cont` binder nothing reads, at each place
    /// it is written (one per alternative of an or-pattern, the first reported), each with
    /// whether it is a struct pattern's shorthand field; `writes` are the whole assignments of
    /// one code only assigns. The fix renames it `_x` at each place and each write.
    Variable {
        at: Vec<(Span, bool)>,
        writes: Vec<Span>,
    },
    /// The names a `use` binds that its file never names, in order; the fix deletes `removal`,
    /// those names and their separators, or the whole `use` when it binds nothing used;
    /// `statement` is that `use` when it starts on another line than the first name, which a
    /// note shows.
    Import {
        names: Vec<Span>,
        removal: Vec<Span>,
        statement: Option<Span>,
    },
    /// A handler field declared `mut` that no clause or `finally` writes or borrows `&mut`
    /// (R-SharedState's writes); `at` is its `mut`, the fix deletes `removal`, `mut `.
    Mut {
        at: Span,
        field: Span,
        removal: Span,
    },
    /// A private item no root (`main`, a `pub` item, a `#[test]`, a trait impl or `canon`
    /// declaration) reaches; `at` is its name.
    Item { kind: ItemKind, at: Span },
    /// An `if let` or `match`, `whole`, that writes out `Option::map`: `scrutinee` with whether
    /// a method call follows it without parentheses, `param` the payload's pattern. Where the
    /// body `writes` what the closure would capture, the function's interface says it writes the
    /// whole of it, where it named the fields, which a caller may rest on.
    Map {
        whole: Span,
        head: MapHead,
        scrutinee: (Span, bool),
        param: Span,
        body: MapBody,
        writes: bool,
    },
}

impl Unused {
    pub fn rule(&self) -> SRule {
        match self {
            Unused::Variable { .. } => SRule::UnusedVar,
            Unused::Import { .. } => SRule::UnusedImport,
            Unused::Mut { .. } => SRule::UnusedMut,
            Unused::Item { .. } => SRule::UnusedItem,
            Unused::Map { .. } => SRule::ManualMap,
        }
    }

    /// The `o.map(|p| e)` a `Map` is, read from `sm`; `None` where a comment would be lost.
    fn as_map(&self, sm: &SourceMap) -> Option<String> {
        let Unused::Map {
            whole,
            head,
            scrutinee: (scrutinee, chains),
            param,
            body,
            ..
        } = *self
        else {
            return None;
        };
        let written = match head {
            MapHead::IfLet(at) => sm.slice(at)?.trim().strip_prefix('=')?,
            MapHead::Match(at) => {
                (sm.slice(at)?.trim().strip_prefix("match"))?.strip_suffix('{')?
            }
        };
        let written = written.trim();
        // Parentheses around the scrutinee are outside its span.
        let of = match chains || written.len() > sm.slice(scrutinee)?.len() {
            true => written.to_string(),
            false => format!("({written})"),
        };
        let call = sm.slice(body.call)?;
        let value = (call.strip_prefix("Some(")?.strip_suffix(')')?).trim();
        let value = value.strip_suffix(',').unwrap_or(value);
        let answer = match body.block {
            Some(at) => {
                let text = sm.slice(at)?;
                let lo = (body.call.lo - at.lo) as usize;
                format!("{}{value}{}", &text[..lo], &text[lo + call.len()..])
            }
            None => value.to_string(),
        };
        let map = format!("{of}.map(|{}| {answer})", sm.slice(param)?);
        let comments = |t: &str| t.matches("//").count() + t.matches("/*").count();
        if comments(sm.slice(whole)?) != comments(&map) {
            return None;
        }
        // After an `else` only a block or another `if` stands.
        let before = |n: u32| {
            sm.slice(Span {
                lo: whole.lo.saturating_sub(n),
                hi: whole.lo,
                ..whole
            })
        };
        match before(16)
            .or_else(|| before(5))?
            .trim_end()
            .ends_with("else")
        {
            true => Some(format!("{{ {map} }}")),
            false => Some(map),
        }
    }

    /// The warning reported, its text read from `sm`.
    pub fn warning(&self, sm: &SourceMap) -> SurfaceError {
        let text = |s: Span| sm.slice(s).unwrap_or_default();
        let mut note = None;
        let (at, msg, fix) = match *self {
            Unused::Variable { ref at, ref writes } => {
                let (first, short) = at[0];
                let x = text(first);
                let named = match short {
                    true => format!("{x}: _{x}"),
                    false => format!("_{x}"),
                };
                let msg = match writes.is_empty() {
                    true => format!("unused variable `{x}`; if that is meant, write `{named}`"),
                    false => format!(
                        "`{x}` is assigned but never read; if that is meant, write `{named}`"
                    ),
                };
                // Each assignment names it too, and each alternative binds it.
                let sites = at.iter().map(|&(s, short)| match short {
                    true => (s, format!("{x}: _{x}")),
                    false => (Span { hi: s.lo, ..s }, "_".to_string()),
                });
                let edits = (writes.iter())
                    .map(|w| (Span { hi: w.lo, ..*w }, "_".to_string()))
                    .chain(sites)
                    .collect();
                let fix = EditFix {
                    title: format!("write `{named}`"),
                    applicable: true,
                    edits,
                };
                (first, msg, Some(fix))
            }
            Unused::Import {
                ref names,
                ref removal,
                statement,
            } => {
                let quoted: Vec<String> = names.iter().map(|&s| format!("`{}`", text(s))).collect();
                let (msg, them, title) = match &quoted[..] {
                    [one] => (
                        format!("unused import {one}: the file never names it"),
                        "it",
                        "remove the unused import",
                    ),
                    [some @ .., last] => (
                        format!(
                            "unused imports {} and {last}: the file never names them",
                            some.join(", ")
                        ),
                        "them",
                        "remove the unused imports",
                    ),
                    [] => unreachable!("an unused import names one name at least"),
                };
                note = statement.map(|s| (s, format!("the `use` that binds {them}")));
                let fix = EditFix {
                    title: title.into(),
                    applicable: true,
                    edits: removal.iter().map(|&s| (s, String::new())).collect(),
                };
                (names[0], msg, Some(fix))
            }
            Unused::Mut { at, field, removal } => {
                let msg = format!(
                    "field `{}` is declared `mut`, but no clause or `finally` writes it or borrows it `&mut`",
                    text(field)
                );
                let fix = EditFix::one("remove `mut`".into(), true, removal, String::new());
                (at, msg, Some(fix))
            }
            Unused::Item { kind, at } => {
                let name = text(at);
                let msg = format!(
                    "{} `{name}` is never used: no `pub` item, `main`, test, `const _` or `canon` declaration reaches it",
                    kind.name(),
                );
                // A `const` is evaluated whether read or not: one kept for that is a check.
                let fix = (kind == ItemKind::Const).then(|| {
                    let title = format!(
                        "`{name}` is evaluated all the same: if it is a compile-time check, name it `_`"
                    );
                    EditFix::one(title, false, at, "_".to_string())
                });
                (at, msg, fix)
            }
            Unused::Map {
                whole,
                scrutinee: (scrutinee, _),
                writes,
                ..
            } => {
                let at = Span {
                    hi: scrutinee.hi,
                    ..whole
                };
                let msg = "this writes out `Option::map`: `None` stays `None`, and `Some` holds what is made of the value";
                let fix = self
                    .as_map(sm)
                    .map(|map| EditFix::one("write the `map`".into(), !writes, whole, map));
                (at, msg.to_string(), fix)
            }
        };
        let mut w = SurfaceError::new(self.rule(), at, msg);
        w.fix = fix.map(Box::new);
        w.notes.extend(note);
        // What an editor fades does nothing; a `map` written out does.
        w.tag = (self.rule() != SRule::ManualMap).then_some(Tag::Unnecessary);
        w
    }
}

impl Uses {
    /// The binders recorded as never read, in source order: one variable per span (a binder
    /// lowered more than once has an id per binding) joined with each alike span (the
    /// alternatives of an or-pattern), read where any of its bindings is. One written `_x`, which
    /// an impl's own body for a provided method binds as the trait names it, says so itself.
    pub fn unread_binders(&self, sm: &SourceMap, out: &mut Vec<Unused>) {
        let mut spans = self.binders.clone();
        spans.sort_unstable();
        spans.dedup();
        let index = |s: &Span| spans.binary_search(s).expect("a bound span");
        let mut root: Vec<usize> = (0..spans.len()).collect();
        for (a, b) in &self.alike {
            if let (Ok(a), Ok(b)) = (spans.binary_search(a), spans.binary_search(b)) {
                let (a, b) = (find(&mut root, a), find(&mut root, b));
                root[a.max(b)] = a.min(b);
            }
        }
        let group: Vec<usize> = (0..spans.len()).map(|i| find(&mut root, i)).collect();
        let mut read = vec![false; spans.len()];
        for (b, s) in self.binders.iter().enumerate() {
            if self.read.contains(b as u32) {
                read[group[index(s)]] = true;
            }
        }
        let meant = |s: Span| sm.slice(s).is_some_and(|x| x.starts_with('_'));
        for r in (0..spans.len()).filter(|&i| group[i] == i && !read[i] && !meant(spans[i])) {
            let at = (0..spans.len())
                .filter(|&i| group[i] == r)
                .map(|i| (spans[i], self.shorthands.contains(&spans[i])))
                .collect();
            let mut writes: Vec<Span> = (self.writes.iter())
                .filter(|(b, _)| group[index(&self.binders[*b as usize])] == r)
                .map(|&(_, at)| at)
                .collect();
            writes.sort();
            writes.dedup();
            out.push(Unused::Variable { at, writes });
        }
    }

    /// The imports recorded as never used, one per `use` in record order; a `use`'s file text
    /// from `sm`, so removing a whole `use` takes its line.
    pub fn unused_imports(&self, sm: &SourceMap, out: &mut Vec<Unused>) {
        let ids: Vec<u32> = (0..self.imports.len() as u32).collect();
        let same = |a: &u32, b: &u32| {
            self.imports[*a as usize].statement == self.imports[*b as usize].statement
        };
        for group in ids.chunk_by(same) {
            let unused: Vec<bool> = group.iter().map(|&i| !self.imported.contains(i)).collect();
            let names: Vec<Span> = (group.iter().zip(&unused))
                .filter(|(_, u)| **u)
                .map(|(&i, _)| self.imports[i as usize].bound)
                .collect();
            let Some(&first) = names.first() else {
                continue;
            };
            let statement = self.imports[group[0] as usize].statement;
            let removal = match unused.iter().all(|&u| u) {
                true => vec![whole_lines(sm, statement)],
                false => {
                    let written: Vec<Span> = (group.iter())
                        .map(|&i| self.imports[i as usize].written)
                        .collect();
                    list_cuts(&written, &unused)
                }
            };
            out.push(Unused::Import {
                names,
                removal,
                statement: on_another_line(sm, statement, first),
            });
        }
    }
}

/// The representative of `i`'s set in the union-find `root`, halving the paths it walks.
fn find(root: &mut [usize], mut i: usize) -> usize {
    while root[i] != i {
        root[i] = root[root[i]];
        i = root[i];
    }
    i
}

/// What deleting the names of a list `written` that `unused` marks deletes, one span per run of
/// them with its separators: up to the next name kept, or from the one kept before a run that
/// ends the list. Some name is kept.
fn list_cuts(written: &[Span], unused: &[bool]) -> Vec<Span> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < written.len() {
        if !unused[k] {
            k += 1;
            continue;
        }
        let end = (k..written.len()).find(|&j| !unused[j]);
        out.push(match end {
            Some(next) => Span {
                hi: written[next].lo,
                ..written[k]
            },
            None => Span {
                lo: written[k - 1].hi,
                ..written[written.len() - 1]
            },
        });
        k = end.unwrap_or(written.len());
    }
    out
}

/// The names a signature or a written type speaks of beside code (design decision 91): the
/// roots of the borrow origins of `tys` (`-> &{a, b} T`, their ranges included) and of the
/// facts `facts`, Core W names of parameters or locals, each part of a contract whether code
/// reads it or not.
pub fn named_roots<'t>(
    tys: impl IntoIterator<Item = &'t Ty>,
    facts: impl IntoIterator<Item = &'t Require>,
    out: &mut Vec<&'t str>,
) {
    fn origins<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
        if let Ty::Borrow(_, _, Some(os)) = t {
            for o in os {
                let range = o.range.iter().flat_map(|(lo, hi)| [lo, hi]);
                out.extend(o.path.first().map(String::as_str));
                out.extend(range.filter_map(|f| f.path.first()).map(String::as_str));
            }
        }
        t.children().for_each(|c| origins(c, out));
    }
    tys.into_iter().for_each(|t| origins(t, out));
    let terms = facts.into_iter().flat_map(|r| [&r.lhs, &r.rhs]);
    out.extend(terms.filter_map(|t| t.path.first()).map(String::as_str));
}

/// `outer` when it starts on a line before `inner`'s.
fn on_another_line(sm: &SourceMap, outer: Span, inner: Span) -> Option<Span> {
    let text = sm.text(outer.file)?;
    text.get(outer.lo as usize..inner.lo as usize)?
        .contains('\n')
        .then_some(outer)
}

/// `span` widened to the lines it covers when nothing else is written on them.
fn whole_lines(sm: &SourceMap, span: Span) -> Span {
    let Some(text) = sm.text(span.file) else {
        return span;
    };
    let (lo, hi) = (span.lo as usize, span.hi as usize);
    let start = text[..lo].rfind('\n').map_or(0, |i| i + 1);
    let end = text[hi..].find('\n').map_or(text.len(), |i| hi + i + 1);
    let blank = |s: &str| s.trim().is_empty();
    match blank(&text[start..lo]) && blank(&text[hi..end]) {
        true => Span {
            lo: start as u32,
            hi: end as u32,
            ..span
        },
        false => span,
    }
}

/// The items of `n` no root reaches over `edges` (each `(from, to)`), the roots being every item
/// `candidate` does not hold of.
pub fn unreached(n: usize, edges: &mut [(u32, u32)], candidate: &Bits) -> Bits {
    edges.sort_unstable();
    let mut reached = Bits::default();
    let mut stack: Vec<u32> = (0..n as u32).filter(|&i| !candidate.contains(i)).collect();
    for &i in &stack {
        reached.insert(i);
    }
    while let Some(i) = stack.pop() {
        let from = edges.partition_point(|&(f, _)| f < i);
        for &(f, t) in &edges[from..] {
            if f != i {
                break;
            }
            if !reached.contains(t) {
                reached.insert(t);
                stack.push(t);
            }
        }
    }
    let mut out = Bits::default();
    for i in (0..n as u32).filter(|&i| !reached.contains(i)) {
        out.insert(i);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bits_truncate_clears_from_the_mark() {
        let mut b = Bits::default();
        for i in [1, 63, 64, 65, 130] {
            b.insert(i);
        }
        b.truncate(65);
        assert!(b.contains(1) && b.contains(63) && b.contains(64));
        assert!(!b.contains(65) && !b.contains(130));
        // A mark past the last word set clears nothing.
        b.truncate(500);
        assert!(b.contains(1) && b.contains(63) && b.contains(64));
    }

    #[test]
    fn list_cuts_take_each_run_with_its_separators() {
        // `{a, b, c, d}` with `b`, `c` and `d` unused, then with `a` and `c` unused.
        let at = |lo, hi| Span {
            lo,
            hi,
            ..Span::default()
        };
        let written = [at(1, 2), at(4, 5), at(7, 8), at(10, 11)];
        assert_eq!(list_cuts(&written, &[false, true, true, true]), [at(2, 11)]);
        assert_eq!(
            list_cuts(&written, &[true, false, true, false]),
            [at(1, 4), at(7, 10)]
        );
    }

    #[test]
    fn unreached_follows_edges_from_every_root() {
        let mut candidate = Bits::default();
        for i in [1, 2, 3, 4] {
            candidate.insert(i);
        }
        // 0 → 1 → 2; 3 ↔ 4 reach each other only.
        let mut edges = vec![(1, 2), (0, 1), (3, 4), (4, 3)];
        let out = unreached(5, &mut edges, &candidate);
        let got: Vec<u32> = (0..5).filter(|&i| out.contains(i)).collect();
        assert_eq!(got, [3, 4]);
    }
}
