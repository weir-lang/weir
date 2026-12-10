//! The navigation index (§12): every identifier a front end resolved to a declaration, with the
//! target it names. Surface lowering records it at its resolution points, and the Core W parse
//! of a `.w` file builds the same index (`core_nav.rs`), so editor queries never resolve a name
//! again and need no successful elaboration or check.
//!
//! Spans are file-absolute (`ItemId::FILE`, `lo`/`hi` are byte offsets in the file);
//! `file_span` converts an item-relative Core W span to that form.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::syntax::{FileId, ItemId, SourceMap, Span};

/// What a resolved identifier names.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Target {
    /// Core W name of a user item, variant or method (as `Names` uses).
    Item(String),
    /// A binder: let, param, pattern, closure param, for, `cont k`, clause param, named row
    /// capability; the span is the binder's identifier.
    Local(Span),
    /// (struct Core W name, field).
    Field(String, String),
    /// (effect Core W name, op).
    Op(String, String),
    /// A type or region parameter; the span is its binder's identifier.
    TypeParam(Span),
    /// The alias a `use` binds an item or module by (`use m::{f as g}`, `use std::buf as b;`);
    /// the span is the alias's identifier in the `use`. An item's alias renames it
    /// (`Nav::aliased`).
    Alias(Span),
    /// A loop label (`'outer: loop`); the span is its declaration's name, after the `'`.
    Label(Span),
}

/// The resolved identifiers of one program: the uses of each target, and each target's
/// declaring identifier. Build it with `record_use`/`record_decl`/`cover` and call `finish`
/// before any query. A program lowered over std's lowering (`lower::StdBase`) records its own
/// files' over std's index, which every such program shares.
#[derive(Clone, Debug, Default)]
pub struct Nav {
    /// Std's index, of files this one does not cover, which answers what this one does not;
    /// it has no base itself.
    base: Option<Arc<Nav>>,
    /// Every resolved occurrence, declarations included (`record_decl` also records one), sorted by `(file, lo, hi)` by `finish`.
    uses: Vec<(Span, Target)>,
    /// The declaring identifier of each target; a prelude target has none.
    decls: BTreeMap<Target, Span>,
    /// The files whose identifiers were resolved: a file that did not parse is absent.
    files: BTreeSet<FileId>,
    /// Each `?` that converts its error (surface.md §5), with the variant it wraps by as the
    /// program writes it (`DashboardError::Sql`) and how the wrapped error leaves: no
    /// identifier, so no use, which rename follows.
    conversions: BTreeMap<Span, (String, TryExit)>,
    /// The item each item alias renames, by the alias's identifier.
    aliased: BTreeMap<Span, Target>,
}

/// How a `?` hands on the `Err` it found (surface.md §5): returned from a function or closure
/// answering a `Result`, else thrown through the `Throw` in scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TryExit {
    Returns,
    Throws,
}

/// `span` (item-relative in a Core W parse) as a file-absolute span.
pub fn file_span(sm: &SourceMap, span: Span) -> Span {
    let lo = sm.offset(span);
    Span {
        file: span.file,
        item: ItemId::FILE,
        lo,
        hi: lo + (span.hi - span.lo),
    }
}

impl Nav {
    /// An index recording a program's files over `base`, std's.
    pub fn over(base: Arc<Nav>) -> Nav {
        debug_assert!(base.base.is_none(), "std's index has no base");
        Nav {
            base: Some(base),
            ..Nav::default()
        }
    }

    /// This index, then its base: what a query reads.
    fn layers(&self) -> impl Iterator<Item = &Nav> {
        std::iter::once(self).chain(self.base.as_deref())
    }

    /// Marks `file` as resolved, though it may hold no identifier.
    pub fn cover(&mut self, file: FileId) {
        self.files.insert(file);
    }

    /// Whether `file` was resolved, so that `target_at` answers for its offsets.
    pub fn covers(&self, file: FileId) -> bool {
        self.layers().any(|n| n.files.contains(&file))
    }

    /// Records that the identifier `at` resolves to `target`. An empty span records nothing.
    pub fn record_use(&mut self, at: Span, target: Target) {
        if at.lo < at.hi {
            self.uses.push((at, target));
        }
    }

    /// Records `at` as the declaring identifier of `target` (the first one recorded wins).
    pub fn record_decl(&mut self, target: Target, at: Span) {
        if at.lo < at.hi {
            self.uses.push((at, target.clone()));
            self.decls.entry(target).or_insert(at);
        }
    }

    /// Sorts the uses by position and drops repeats; the queries require it. Every span is
    /// file-absolute, so equal keys are equal entries and the sort need not be stable.
    pub fn finish(&mut self) {
        self.uses.sort_unstable_by(|(a, ta), (b, tb)| {
            (a.file, a.lo, a.hi)
                .cmp(&(b.file, b.lo, b.hi))
                .then_with(|| ta.cmp(tb))
        });
        self.uses.dedup();
    }

    /// The target of the identifier at byte `offset` of `file`, or of the one ending there.
    pub fn target_at(&self, file: FileId, offset: u32) -> Option<&Target> {
        self.at(file, offset).map(|(_, t)| t)
    }

    /// The identifier at byte `offset` of `file`, or the one ending there, with its target.
    pub fn at(&self, file: FileId, offset: u32) -> Option<(Span, &Target)> {
        let layer = (self.layers())
            .find(|n| n.files.contains(&file))
            .unwrap_or(self);
        layer.own_at(file, offset)
    }

    fn own_at(&self, file: FileId, offset: u32) -> Option<(Span, &Target)> {
        let at = |s: &Span| s.file == file;
        // The last identifier starting at or before `offset`, when it covers `offset`.
        let before = self
            .uses
            .partition_point(|(s, _)| (s.file, s.lo) <= (file, offset));
        if let Some((s, t)) = before.checked_sub(1).map(|i| &self.uses[i])
            && at(s)
            && offset < s.hi
        {
            return Some((*s, t));
        }
        // The last identifier starting before `offset`, when it ends at `offset`.
        let ending = self
            .uses
            .partition_point(|(s, _)| (s.file, s.lo) < (file, offset));
        ending
            .checked_sub(1)
            .map(|i| &self.uses[i])
            .filter(|(s, _)| at(s) && s.hi == offset)
            .map(|(s, t)| (*s, t))
    }

    /// Every target the identifier `at` resolves to: two where one identifier stands for two
    /// names (a shorthand field `P { a }` is the field `a` and the local `a`).
    pub fn targets_at(&self, at: Span) -> impl Iterator<Item = &Target> {
        let key = |s: &Span| (s.file, s.lo, s.hi);
        self.layers().flat_map(move |n| {
            let from = n.uses.partition_point(|(s, _)| key(s) < key(&at));
            (n.uses[from..].iter())
                .take_while(move |(s, _)| key(s) == key(&at))
                .map(|(_, t)| t)
        })
    }

    /// The declaring identifier of `target`; `None` for a prelude target. The first recorded
    /// wins: std's, before the program's.
    pub fn decl(&self, target: &Target) -> Option<Span> {
        let mut layers: Vec<&Nav> = self.layers().collect();
        layers.reverse();
        layers
            .into_iter()
            .find_map(|n| n.decls.get(target).copied())
    }

    /// Every resolved occurrence of `target`, its declaration excluded: the program's files'
    /// first, in load order, then std's, in path order, each file's in position order.
    pub fn uses<'a>(&'a self, target: &'a Target) -> impl Iterator<Item = Span> + 'a {
        let decl = self.decl(target);
        let mut all: Vec<Span> = (self.layers())
            .flat_map(|n| n.uses.iter())
            .filter(|(s, t)| t == target && Some(*s) != decl)
            .map(|(s, _)| *s)
            .collect();
        all.sort_unstable_by_key(|s| (s.file.embedded().is_some(), s.file, s.lo, s.hi));
        all.into_iter()
    }

    /// Records that the `?` at `at` wraps its error by `variant`, written as the program does,
    /// and hands it on by `exit`.
    pub fn record_conversion(&mut self, at: Span, variant: String, exit: TryExit) {
        self.conversions.insert(at, (variant, exit));
    }

    /// The variant the `?` at byte `offset` of `file` wraps its error by, when it converts, and
    /// how it hands the error on.
    pub fn conversion_at(&self, file: FileId, offset: u32) -> Option<(&str, TryExit)> {
        (self.layers().flat_map(|n| n.conversions.iter()))
            .find(|(s, _)| s.file == file && s.lo <= offset && offset < s.hi)
            .map(|(_, (v, exit))| (v.as_str(), *exit))
    }

    /// Records that the item alias whose identifier is `alias` renames `target`.
    pub fn record_alias(&mut self, alias: Span, target: Target) {
        self.aliased.insert(alias, target);
    }

    /// Makes each recorded use, in the file of item alias `alias`, of the item it renames that
    /// is spelled as the alias (`spelled`) a use of the alias, but `name_at`, the item's own
    /// name in the `use`. No other identifier both names that item and is spelled so, unless
    /// the alias is the item's own name: a qualified path names the item by that. Call before
    /// `finish`.
    pub fn retarget(&mut self, alias: Span, name_at: Span, spelled: impl Fn(Span) -> bool) {
        let Some(item) = self.aliased.get(&alias) else {
            return;
        };
        for (s, t) in &mut self.uses {
            if s.file == alias.file && *s != name_at && t == item && spelled(*s) {
                *t = Target::Alias(alias);
            }
        }
    }

    /// The item `target` renames when it is an item's alias.
    pub fn aliased(&self, target: &Target) -> Option<&Target> {
        match target {
            Target::Alias(at) => self.layers().find_map(|n| n.aliased.get(at)),
            _ => None,
        }
    }

    /// What `target` names through an alias: the item an item's alias renames, else `target`.
    pub fn through_alias<'a>(&'a self, target: &'a Target) -> &'a Target {
        self.aliased(target).unwrap_or(target)
    }

    /// The aliases renaming `target`, in position order.
    pub fn aliases_of<'a>(&'a self, target: &'a Target) -> impl Iterator<Item = Target> + 'a {
        let mut all: Vec<Span> = (self.layers().flat_map(|n| n.aliased.iter()))
            .filter(|(_, t)| *t == target)
            .map(|(at, _)| *at)
            .collect();
        all.sort_unstable();
        all.into_iter().map(Target::Alias)
    }
}
