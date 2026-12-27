//! `weir interface --diff`, `--since` and `--blame`: how each item moved between a base
//! version of a program and the current one, by what a caller can observe of it
//! (docs/research/agent-codebase.md P5). An item's interface is what its callers are checked
//! against (Invariant 6), so a reviewer reads the items listed above `body` and opens no other
//! body to know what the change lets code do.
//!
//! A function's two interfaces are compared in R-Interface's order (`InterfaceReader::order`),
//! read over the current program's signature; every other comparison is of text: headers,
//! interface lines, and an item's canonical Core W for what is left.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::Analysis;
use crate::check::{
    InterfaceItem, InterfaceOrder, InterfaceReader, ItemInterface, interface_fn_mark,
    interface_same_header,
};
use crate::package::reach::{self, Whose};
use crate::package::{code_names, committed_answers, declared_names};
use crate::surface::Shown;
use crate::syntax::{CanonDecl, Evaluable, FileId, ItemRef, Program, Span};
use crate::{Failure, print, stdlib};

/// How an item moved from the base program to the current one, the worst for a caller first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    /// Only the base program has the item, or only the base shows it outside its module.
    Removed,
    /// The header differs: its parameters, capabilities, types, or a `const`'s value.
    Signature,
    /// The interface lines differ and neither interface is below the other, or the item is one
    /// R-Interface orders nothing of (a handler, a drop glue), or a line does not read back.
    Changed,
    /// Above the base interface in some component and below it in none: a caller checked
    /// against the base may no longer check.
    Widened,
    /// An item new to callers outside the package that names an effect or atom a dependent's
    /// ceiling bounds and nothing they could run of the base names (R-Ceiling clause 2).
    Ceiling,
    /// A `canon` new in the current program at none of the program's own types: an impl of
    /// the trait for every type, or for one the package does not declare.
    Blanket,
    /// The package's manifest grants `unsafe` to a module where the base's granted none.
    Grant,
    /// Below the base interface: every caller checked against the base still checks.
    Narrowed,
    /// Only the current program has the item, or only the current one shows it outside its
    /// module.
    Added,
    /// A type, effect, bound, `extern` or `canon` declaration whose text differs, or a struct
    /// whose fields shown outside its module differ. Core W marks none of these `pub`, so whom
    /// it reaches is read from the surface's `pub` and from the items listed with it.
    Declaration,
    /// The package's manifest states other lines, none of them a first `unsafe` grant.
    Manifest,
    /// The same interface over a different body, compared as canonical Core W.
    Body,
}

impl Class {
    fn label(self) -> &'static str {
        match self {
            Class::Removed => "removed",
            Class::Signature => "signature",
            Class::Changed => "changed",
            Class::Widened => "widened",
            Class::Ceiling => "ceiling",
            Class::Blanket => "blanket",
            Class::Grant => "grant",
            Class::Narrowed => "narrowed",
            Class::Added => "added",
            Class::Declaration => "decl",
            Class::Manifest => "manifest",
            Class::Body => "body",
        }
    }

    /// What this move of an item callers outside its module see means for them, from what the
    /// class says a caller checked against the base can observe:
    /// - `Removed`: breaking, the caller names an item that is gone or hidden from it.
    /// - `Signature`: breaking, the caller's call was typed and elaborated against another header.
    /// - `Changed`: breaking, the interfaces are in no order, so nothing shows the caller still
    ///   checks.
    /// - `Widened`: breaking, the caller may no longer check (R-Interface's order).
    /// - `Ceiling`: breaking, a depender whose `dep` line has a ceiling is R-Ceiling at the new
    ///   item whether or not it runs it, until its manifest admits what it names.
    /// - `Blanket`: breaking, a depender's own impl of the trait may now overlap it (R-Canon's
    ///   coherence table, S-Coherence).
    /// - `Grant`: breaking, every depender's `dep` line must now end in `unsafe` (R-UnsafeDep).
    /// - `Narrowed`: additive, every caller still checks and may now do more around the call.
    ///   Only a function is narrowed, and no code implements a function: what implements or
    ///   handles is a handler of an effect, whose operations are declarations and whose own
    ///   facts are `Changed`, so a narrowed function breaks no implementer either.
    /// - `Added`: additive, no caller of the base named it.
    /// - `Declaration`: breaking, a type, effect or bound a caller's code is checked against
    ///   reads otherwise; one no `pub` item reaches is not counted at all (`Moved::public`).
    /// - `Manifest`: internal, `unsafe` acceptance and ceilings are per `dep` line, of the
    ///   dependencies it names, so no depender's line reads another line of the manifest.
    /// - `Body`: internal to every caller that is checked against the interface alone
    ///   (Invariant 6); a depender's `const` initialiser runs the body of a function its
    ///   interface marks `const` (R-Comptime clause 8), which the verdict names apart
    ///   (`Change::evaluated`).
    pub fn compat(self) -> Compat {
        match self {
            Class::Removed => Compat::Breaking,
            Class::Signature => Compat::Breaking,
            Class::Changed => Compat::Breaking,
            Class::Widened => Compat::Breaking,
            Class::Ceiling => Compat::Breaking,
            Class::Blanket => Compat::Breaking,
            Class::Grant => Compat::Breaking,
            Class::Narrowed => Compat::Additive,
            Class::Added => Compat::Additive,
            Class::Declaration => Compat::Breaking,
            Class::Manifest => Compat::Internal,
            Class::Body => Compat::Internal,
        }
    }
}

/// What a change is to the callers of a package, least to most: the part of a release's
/// version it moves under semantic versioning (`Compat::bump`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Compat {
    /// No caller outside the package can tell.
    Internal,
    /// Every caller checked against the base still checks, and something new is offered.
    Additive,
    /// A caller checked against the base may no longer check.
    Breaking,
}

/// Which series a release's version is in: semantic versioning reads a `0.x` change apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Series {
    /// Before 1.0.
    Initial,
    /// From 1.0 on.
    Stable,
}

/// The part of `major.minor.patch` a release moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bump {
    Major,
    Minor,
    Patch,
}

impl fmt::Display for Bump {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Bump::Major => "major",
            Bump::Minor => "minor",
            Bump::Patch => "patch",
        })
    }
}

impl Compat {
    /// The bump a change of this compatibility means: before 1.0 a breaking change is a minor
    /// bump and every other a patch one; from 1.0 major, minor, patch.
    pub fn bump(self, series: Series) -> Bump {
        match (self, series) {
            (Compat::Breaking, Series::Initial) => Bump::Minor,
            (Compat::Breaking, Series::Stable) => Bump::Major,
            (Compat::Additive, Series::Initial) => Bump::Patch,
            (Compat::Additive, Series::Stable) => Bump::Minor,
            (Compat::Internal, _) => Bump::Patch,
        }
    }
}

impl fmt::Display for Compat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Compat::Internal => "internal",
            Compat::Additive => "additive",
            Compat::Breaking => "breaking",
        })
    }
}

/// What a verdict is of: a package's every module, or one file outside every package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    Package(String),
    File(String),
}

/// What changed between two versions: the items that differ, worst first, and the `pub`
/// functions a depender's `const` may run whose run may now differ.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Change {
    pub moved: Vec<Moved>,
    /// Each `pub const fn` of both versions (R-Comptime clause 8) whose body, or that of a
    /// function it names, differs: a depender's `const` evaluating it sees the new body though
    /// its interface is the same.
    pub evaluated: Vec<String>,
}

impl Change {
    /// `m` among the items, in report order.
    pub fn add(&mut self, m: Moved) {
        self.moved.push(m);
        self.moved
            .sort_by(|a, b| (a.class, &a.header).cmp(&(b.class, &b.header)));
    }

    /// The worst of its items' compatibility.
    pub fn compat(&self) -> Compat {
        (self.moved.iter().map(Moved::compat).max()).unwrap_or(Compat::Internal)
    }
}

/// The compatibility of a whole change of `subject`: the worst of its items'.
pub struct Verdict<'m> {
    pub compat: Compat,
    change: &'m Change,
    subject: &'m Subject,
}

pub fn verdict<'m>(change: &'m Change, subject: &'m Subject) -> Verdict<'m> {
    Verdict {
        compat: change.compat(),
        change,
        subject,
    }
}

/// `a`, `a`, `b` and `a`, `b`, `c` and <k> more: the first three of `names`.
fn some<'n>(f: &mut fmt::Formatter<'_>, names: impl Iterator<Item = &'n str>) -> fmt::Result {
    const NAMED: usize = 3;
    let names: Vec<&str> = names.collect();
    for (i, n) in names.iter().take(NAMED).enumerate() {
        let sep = if i == 0 { "" } else { ", " };
        write!(f, "{sep}`{n}`")?;
    }
    if names.len() > NAMED {
        write!(f, " and {} more", names.len() - NAMED)?;
    }
    Ok(())
}

/// `compatibility of <subject>: <compat> (<n> items: <class> `<name>`, … and <k> more):
/// <bump>`, naming the first three items whose move is the verdict's, in report order, then
/// what a depender's ceiling must newly admit and which `const`-callable functions' bodies
/// moved.
impl fmt::Display for Verdict<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const NAMED: usize = 3;
        match self.subject {
            Subject::Package(p) => write!(f, "compatibility of package `{p}`: ")?,
            Subject::File(p) => write!(f, "compatibility of file `{p}`: ")?,
        }
        write!(f, "{} (", self.compat)?;
        let mut by = (self.change.moved.iter()).filter(|m| m.compat() == self.compat);
        match by.clone().count() {
            0 => f.write_str("no item differs")?,
            n => {
                write!(f, "{n} {}:", if n == 1 { "item" } else { "items" })?;
                for (i, m) in by.by_ref().take(NAMED).enumerate() {
                    let sep = if i == 0 { " " } else { ", " };
                    write!(f, "{sep}{} `{}`", m.class.label(), m.name)?;
                }
                if n > NAMED {
                    write!(f, " and {} more", n - NAMED)?;
                }
            }
        }
        let (before, after) = (
            self.compat.bump(Series::Initial),
            self.compat.bump(Series::Stable),
        );
        if before == after {
            write!(f, "): a {before} release")?;
        } else {
            write!(
                f,
                "): a {before} release before 1.0, a {after} one from 1.0"
            )?;
        }
        let admits: BTreeSet<&str> = (self.change.moved.iter())
            .filter(|m| m.compat() == Compat::Breaking)
            .flat_map(|m| m.admits.iter().map(String::as_str))
            .collect();
        if !admits.is_empty() {
            f.write_str("; a dependent's ceiling must admit ")?;
            some(f, admits.into_iter())?;
        }
        if !self.change.evaluated.is_empty() {
            f.write_str("; a dependent's `const` evaluating ")?;
            some(f, self.change.evaluated.iter().map(String::as_str))?;
            f.write_str(" runs its new body")?;
        }
        Ok(())
    }
}

/// One item that differs, in the names its program's author reads (`syntax::rename`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moved {
    pub class: Class,
    /// Whether code outside the item's module was checked against it: `pub` in the base
    /// program, or in the current one for an item the base lacks; for an item Core W cannot
    /// mark `pub` (a type, effect, bound, `extern`, `canon`, handler or drop glue), written
    /// `pub` in the surface or named by a `pub` item's interface, directly or through such
    /// items (`Version::reach`).
    pub public: bool,
    /// The item's name as its author writes it: a declaration's with its kind (`struct P`), a
    /// `canon`'s as what it makes canonical (`canon E<τ>`).
    pub name: String,
    /// The current header; the base one of a removed item.
    pub header: String,
    /// The base header, where the header is what differs.
    pub was: Option<String>,
    /// The interface lines only the base item has, then those only the current one has.
    pub lost: Vec<String>,
    pub gained: Vec<String>,
    /// What a depender's ceiling must newly admit (`Class::Ceiling`).
    pub admits: Vec<String>,
}

impl Moved {
    /// What the move means for callers: its class's, for an item they were checked against.
    pub fn compat(&self) -> Compat {
        if self.public {
            self.class.compat()
        } else {
            Compat::Internal
        }
    }

    /// An item with a header and nothing under it.
    fn bare(class: Class, public: bool, name: String, header: String) -> Moved {
        Moved {
            class,
            public,
            name,
            header,
            was: None,
            lost: Vec::new(),
            gained: Vec::new(),
            admits: Vec::new(),
        }
    }
}

/// The manifest's name, which a manifest's move is listed as.
const MANIFEST: &str = crate::surface::MANIFEST;

/// How a package's manifest moved, `base` and `cur` its two texts: `None` when they state the
/// same lines (comments and spacing aside). A first `unsafe` grant is `Grant`; any other line is
/// `Manifest`, read by no depender's line.
pub fn manifest(base: &str, cur: &str) -> Option<Moved> {
    fn lines(text: &str) -> BTreeSet<String> {
        (text.lines())
            .map(|l| l.split_once('#').map_or(l, |(code, _)| code))
            .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
            .filter(|l| !l.is_empty())
            .collect()
    }
    let grants = |t: &str| crate::package::parse(t).is_ok_and(|p| !p.unsafe_modules.is_empty());
    let (old, new) = (lines(base), lines(cur));
    if old == new {
        return None;
    }
    let class = if !grants(base) && grants(cur) {
        Class::Grant
    } else {
        Class::Manifest
    };
    Some(Moved {
        lost: old.difference(&new).cloned().collect(),
        gained: new.difference(&old).cloned().collect(),
        ..Moved::bare(class, true, MANIFEST.to_string(), MANIFEST.to_string())
    })
}

/// `class header`, then `was` the base header, `- ` each lost line and `+ ` each gained one.
impl fmt::Display for Moved {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:<9} {}", self.class.label(), self.header)?;
        if let Some(was) = &self.was {
            write!(f, "\n  was {was}")?;
        }
        for l in &self.lost {
            write!(f, "\n  - {l}")?;
        }
        for l in &self.gained {
            write!(f, "\n  + {l}")?;
        }
        Ok(())
    }
}

/// An item's kind keyword and Core W name: what identifies it in both programs. A `canon`
/// declares no name and is keyed by its text, so an edited one reads as one removed and one
/// added.
type Key<'a> = (&'static str, Cow<'a, str>);

/// Every user item of `prog` by key: none of the prelude's or std's.
fn items<'a>(an: &'a Analysis, prog: &'a Program) -> BTreeMap<Key<'a>, ItemRef<'a>> {
    let std = |i: &ItemRef| {
        let file = i.span().file;
        file == FileId::Prelude || stdlib::is_std(std::path::Path::new(an.sources().name(file)))
    };
    (prog.items().filter(|i| !std(i)))
        .map(|i| {
            let name = match i.name() {
                Some(n) => Cow::Borrowed(n),
                None => Cow::Owned(print::item_quoted(i)),
            };
            ((kind(i), name), i)
        })
        .collect()
}

fn kind(i: ItemRef) -> &'static str {
    match i {
        ItemRef::Effect(_) => "effect",
        ItemRef::Limit(_) => "limit",
        ItemRef::Struct(_) => "struct",
        ItemRef::Enum(_) => "enum",
        ItemRef::Fn(_) => "fn",
        ItemRef::Extern(_) => "extern",
        ItemRef::Handler(_) => "handler",
        ItemRef::Const(_) => "const",
        ItemRef::Canon(_) => "canon",
    }
}

/// The key of the item `i` is the interface of: a drop glue's is its struct's.
fn interface_key(i: &ItemInterface) -> Key<'_> {
    let (kind, name) = match &i.item {
        InterfaceItem::Fn(n) => ("fn", n),
        InterfaceItem::Handler(n) => ("handler", n),
        InterfaceItem::Drop(n) => ("struct", n),
        InterfaceItem::Const(n) => ("const", n),
    };
    (kind, Cow::Borrowed(name))
}

fn texts(i: &ItemInterface) -> Vec<&str> {
    i.lines.iter().map(|l| l.text.as_str()).collect()
}

/// How function `name`'s interface `new` compares with `old`, both read over the current
/// signature: `None` when a line of either does not read back or neither is below the other.
fn order(
    reader: &InterfaceReader,
    name: &str,
    new: &[&str],
    old: &[&str],
) -> Option<InterfaceOrder> {
    reader.read(name, new).ok()?;
    reader.read(name, old).ok()?;
    match reader.order(name, new, old).ok()? {
        InterfaceOrder::Wider => (reader.order(name, old, new).ok()? == InterfaceOrder::Narrower)
            .then_some(InterfaceOrder::Wider),
        o => Some(o),
    }
}

fn idents(s: &str) -> impl Iterator<Item = &str> + Clone {
    (s.split(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|w| !w.is_empty())
}

/// One checked version of the program as a comparison reads it: its user items by key and
/// their names, what its surface shows outside each module (nothing for a Core W program), the
/// items without a `pub` of their own that code outside the package reaches, and what a
/// depender's ceiling bounds: of each item it may run, by name, and of them all.
struct Version<'a> {
    an: &'a Analysis,
    prog: &'a Program,
    items: BTreeMap<Key<'a>, ItemRef<'a>>,
    names: BTreeSet<&'a str>,
    exposure: Option<&'a Shown>,
    reach: BTreeSet<Key<'a>>,
    asks: BTreeMap<&'a str, Asks>,
    authority: BTreeSet<String>,
}

/// What an item names that a depender's ceiling bounds: its code's row, and its declaration.
struct Asks {
    code: BTreeSet<String>,
    declared: BTreeSet<String>,
}

impl<'a> Version<'a> {
    fn new(an: &'a Analysis) -> Result<Version<'a>, &'a Failure> {
        let prog = an.program()?;
        let items = items(an, prog);
        let names = items.values().filter_map(|i| i.name()).collect();
        let exposure = an.surface_names().map(crate::surface::Names::exposure);
        let mut v = Version {
            an,
            prog,
            items,
            names,
            exposure,
            reach: BTreeSet::new(),
            asks: BTreeMap::new(),
            authority: BTreeSet::new(),
        };
        v.reach = v.reach()?;
        v.asks = v.asks();
        v.authority = (v.asks.values())
            .flat_map(|a| a.code.iter().chain(&a.declared).cloned())
            .collect();
        Ok(v)
    }

    /// `text`, written at `at` in this version, as its sources show it (`rename`).
    fn shown(&self, at: Span, text: &str) -> String {
        self.an.shown(at, text)
    }

    /// `asked`, of this version's asks, that nothing of `base` names, each as written at `at`.
    fn beyond(&self, asked: &BTreeSet<String>, base: &Version, at: Span) -> Vec<String> {
        (asked.iter())
            .filter(|e| !base.authority.contains(*e))
            .map(|e| self.shown(at, e))
            .collect()
    }

    /// What each item a depender may run names that its ceiling bounds, the package's own
    /// effects aside, whose handlers its callers choose, unless a `link` handler makes one
    /// foreign (R-Ceiling clause 2).
    fn asks(&self) -> BTreeMap<&'a str, Asks> {
        let own = |e: &str| {
            self.items.contains_key(&("effect", Cow::Borrowed(e))) && !reach::foreign(self.prog, e)
        };
        let bounded = |names: Vec<String>| names.into_iter().filter(|e| !own(e)).collect();
        let whose = |s: Span| match s.file == FileId::Prelude
            || stdlib::is_std(std::path::Path::new(self.an.sources().name(s.file)))
        {
            true => Whose::Other,
            false => Whose::Own,
        };
        let answers = committed_answers(self.prog);
        (reach::reached(self.prog, self.an.surface_names(), &whose, &answers).into_iter())
            .map(|i| {
                let asks = Asks {
                    code: bounded(code_names(self.prog, &i)),
                    declared: bounded(declared_names(&i)),
                };
                (i.name(), asks)
            })
            .collect()
    }

    /// Whether the item at `key` is written `pub`: a function or constant by Core W's mark,
    /// anything else by the surface's.
    fn written_pub(&self, key: &Key) -> bool {
        match self.items.get(key) {
            Some(ItemRef::Fn(f)) => f.public,
            Some(ItemRef::Const(c)) => c.public,
            Some(_) => self
                .exposure
                .is_some_and(|e| e.items.contains(key.1.as_ref())),
            None => false,
        }
    }

    /// Whether code outside the package was checked against the item at `key`.
    fn counts(&self, key: &Key) -> bool {
        // An abort consumer, or an effect-generic handler's clause, runs for code that does not
        // name it.
        let runs = key.0 == "fn" && self.asks.contains_key(key.1.as_ref());
        self.written_pub(key) || self.reach.contains(key) || runs
    }

    /// The fields of struct `key` its surface does not show outside its module.
    fn private_fields(&self, key: &Key) -> Option<&'a Vec<String>> {
        self.exposure?.private_fields.get(key.1.as_ref())
    }

    /// Whether `canon` `c` is at none of the program's own items: a blanket impl, or one at a
    /// type the package does not declare.
    fn blanket(&self, c: &CanonDecl) -> bool {
        let text = print::item_quoted(ItemRef::Canon(c));
        canon_at(c, &text, &self.names).next().is_none()
    }

    /// The keys of the items Core W cannot mark `pub` (all but functions and `const`s) that
    /// code outside the package reaches: written `pub` in the surface, named by a `pub` item's
    /// interface, or named by the text of an item so reached (a clause's inline hint names
    /// nothing); a `canon` is reached as `canon_reached` says.
    fn reach(&self) -> Result<BTreeSet<Key<'a>>, &'a Failure> {
        let unmarked: Vec<(&Key<'a>, ItemRef<'a>, String)> = (self.items.iter())
            .filter(|(k, _)| !matches!(k.0, "fn" | "const"))
            .map(|(k, &i)| (k, i, print::unhinted(print::item_quoted(i))))
            .collect();
        let mut seen: BTreeSet<&str> = (self.exposure.iter())
            .flat_map(|e| e.items.iter().map(String::as_str))
            .collect();
        for i in self.an.printed_interfaces()?.filter(|i| i.public) {
            seen.extend(idents(&i.header));
            seen.extend(i.lines.iter().flat_map(|l| idents(&l.text)));
        }
        let mut reached = vec![false; unmarked.len()];
        loop {
            let mut grew = false;
            for ((_, item, text), done) in unmarked.iter().zip(&mut reached) {
                let hit = !*done
                    && match item {
                        ItemRef::Canon(c) => canon_reached(c, text, &self.names, &seen),
                        i => i.name().is_some_and(|n| seen.contains(n)),
                    };
                if hit {
                    (*done, grew) = (true, true);
                    seen.extend(idents(text));
                }
            }
            if !grew {
                break;
            }
        }
        Ok((unmarked.into_iter().zip(reached))
            .filter_map(|((k, ..), r)| r.then(|| k.clone()))
            .collect())
    }
}

/// The program's own items (`names`) that `canon` `c`, of text `text`, is at: those its text
/// names other than its effect and handler.
fn canon_at<'t>(
    c: &'t CanonDecl,
    text: &'t str,
    names: &'t BTreeSet<&str>,
) -> impl Iterator<Item = &'t str> {
    idents(text).filter(move |w| *w != c.effect && *w != c.handler && names.contains(w))
}

/// Whether a caller can use `canon` `c` (of text `text`): one of the program's own items it is
/// at (`names`) is reached, or it is at none and its effect is. Its handler, when reached, names
/// the types it is at, so it reaches them.
fn canon_reached(c: &CanonDecl, text: &str, names: &BTreeSet<&str>, seen: &BTreeSet<&str>) -> bool {
    let mut at = canon_at(c, text, names).peekable();
    match at.peek() {
        Some(_) => at.any(|w| seen.contains(w)),
        None => seen.contains(c.effect.as_str()),
    }
}

/// A base program and the current one, both checked, with the reader of the current
/// signatures.
struct Pair<'a> {
    base: Version<'a>,
    cur: Version<'a>,
    reader: InterfaceReader<'a>,
}

impl<'a> Pair<'a> {
    fn new(base: &'a Analysis, cur: &'a Analysis) -> Result<Pair<'a>, &'a Failure> {
        let (base, cur) = (Version::new(base)?, Version::new(cur)?);
        let reader = InterfaceReader::new(cur.prog);
        Ok(Pair { base, cur, reader })
    }

    /// How the declarations with no interface of their own (`struct`, `enum`, `effect`, `bound`,
    /// `extern`, `canon`) moved, compared as text and by what each version's surface shows:
    /// each one added or changed, then each removed.
    fn declarations(&self, out: &mut Vec<Moved>) {
        let declares = |k: &Key| !matches!(k.0, "fn" | "handler" | "const");
        // Named by kind, `struct P`; a `canon` by what it makes canonical, `canon E<τ>`.
        let named = |v: &Version, key: &Key, i: ItemRef| {
            let header = match i.name() {
                Some(_) => v.shown(i.span(), &format!("{} {}", key.0, key.1)),
                None => v.shown(i.span(), key.1.lines().next().unwrap_or(&key.1)),
            };
            let name = header.split(" = ").next().unwrap_or(&header).to_string();
            (name, header)
        };
        for (key, &new) in self.cur.items.iter().filter(|(k, _)| declares(k)) {
            let (class, public) = match self.base.items.get(key) {
                None => match new {
                    // A depender's impl of a trait the package does not own, or showed it, may
                    // overlap the new one.
                    ItemRef::Canon(c) if self.cur.blanket(c) => {
                        let effect = ("effect", Cow::Borrowed(c.effect.as_str()));
                        let foreign = !self.base.items.contains_key(&effect);
                        (Class::Blanket, foreign || self.base.counts(&effect))
                    }
                    _ => (Class::Added, self.cur.counts(key)),
                },
                Some(&old) => match (self.base.written_pub(key), self.cur.written_pub(key)) {
                    (true, false) => (Class::Removed, true),
                    (false, true) => (Class::Added, true),
                    _ if print::item_text(old) != print::item_text(new)
                        || self.base.private_fields(key) != self.cur.private_fields(key) =>
                    {
                        (Class::Declaration, self.base.counts(key))
                    }
                    _ => continue,
                },
            };
            let (name, header) = named(&self.cur, key, new);
            // A struct's drop glue is told as an interface.
            let asked = (new.name().and_then(|n| self.cur.asks.get(n)))
                .filter(|_| class == Class::Added && public)
                .map(|a| &a.declared);
            out.push(self.new_item(asked, public, new.span(), class, (name, header)));
        }
        let gone = |(k, _): &(&Key, &ItemRef)| declares(k) && !self.cur.items.contains_key(*k);
        for (key, &old) in self.base.items.iter().filter(gone) {
            let (name, header) = named(&self.base, key, old);
            out.push(Moved::bare(
                Class::Removed,
                self.base.counts(key),
                name,
                header,
            ));
        }
    }

    /// `item`, an interface of the current program, as new to callers outside its module.
    fn added(&self, item: &ItemInterface, name: String, header: String) -> Moved {
        let public = self.cur.counts(&interface_key(item));
        let asked = self
            .cur
            .asks
            .get(item.item.name())
            .map(|a| match item.item {
                // Its struct's declaration tells the rest.
                InterfaceItem::Drop(_) => a.code.clone(),
                _ => a.code.union(&a.declared).cloned().collect(),
            });
        self.new_item(
            asked.as_ref().filter(|_| public),
            public,
            item.decl,
            Class::Added,
            (name, header),
        )
    }

    /// An item new to callers at `at`: `Ceiling` when what it asks for (`asked`) is more than
    /// anything of the base does, else `class`.
    fn new_item(
        &self,
        asked: Option<&BTreeSet<String>>,
        public: bool,
        at: Span,
        class: Class,
        (name, header): (String, String),
    ) -> Moved {
        let admits = asked.map_or(Vec::new(), |a| self.cur.beyond(a, &self.base, at));
        if admits.is_empty() {
            return Moved::bare(class, public, name, header);
        }
        Moved {
            gained: vec![format!(
                "names {}, which nothing of the base does",
                admits.join(", ")
            )],
            admits,
            ..Moved::bare(Class::Ceiling, public, name, header)
        }
    }

    /// How `item`, an interface of the current program, moved from `was`, the base's of the
    /// same key: `None` when a caller and a reader of its body see the same.
    fn interface(&self, was: Option<&ItemInterface>, item: &ItemInterface) -> Option<Moved> {
        let header = self.cur.shown(item.decl, &item.header);
        let key = interface_key(item);
        let name = self.cur.shown(item.decl, &key.1);
        // A struct's text and what it shows are compared as a declaration, its glue's
        // interface here.
        let glue = matches!(item.item, InterfaceItem::Drop(_));
        let shown = (self.base.written_pub(&key), self.cur.written_pub(&key));
        let was = match was {
            Some(was) if glue || shown.0 == shown.1 => was,
            Some(_) if shown.0 => return Some(Moved::bare(Class::Removed, true, name, header)),
            _ => return Some(self.added(item, name, header)),
        };
        let public = self.base.counts(&key);
        let (new, old) = (texts(item), texts(was));
        let lost: Vec<String> = (old.iter().filter(|l| !new.contains(l)))
            .map(|l| self.base.shown(was.decl, l))
            .collect();
        let gained: Vec<String> = (new.iter().filter(|l| !old.contains(l)))
            .map(|l| self.cur.shown(item.decl, l))
            .collect();
        // The `const` mark is compared apart: gaining it is additive, losing it breaks a
        // dependent's `const` calling the function (R-Comptime clause 8).
        let ((was_mark, was_head), (mark, head)) = (
            interface_fn_mark(&was.header),
            interface_fn_mark(&item.header),
        );
        let remarked = mark != was_mark;
        let class = match (&item.item, new == old) {
            _ if !interface_same_header(&was_head, &head) => Some(Class::Signature),
            _ if was_mark == Evaluable::Declared && mark == Evaluable::Implied => {
                Some(Class::Signature)
            }
            (_, true) => remarked.then_some(Class::Narrowed),
            (InterfaceItem::Fn(name), false) => match order(&self.reader, name, &new, &old) {
                Some(InterfaceOrder::Same) => remarked.then_some(Class::Narrowed),
                Some(InterfaceOrder::Narrower) => Some(Class::Narrowed),
                Some(InterfaceOrder::Wider) => Some(Class::Widened),
                None => Some(Class::Changed),
            },
            (_, false) => Some(Class::Changed),
        };
        let same_text = || match (self.base.items.get(&key), self.cur.items.get(&key)) {
            (Some(&a), Some(&b)) => print::item_text(a) == print::item_text(b),
            // An effect's own `canon` handler, which the declaration gives (R-Canonical), is
            // compared as that declaration.
            (a, b) => a.is_none() && b.is_none(),
        };
        match class {
            Some(class) => Some(Moved {
                was: (class == Class::Signature).then(|| self.base.shown(was.decl, &was.header)),
                lost,
                gained,
                ..Moved::bare(class, public, name, header)
            }),
            None if !glue && !same_text() => Some(Moved::bare(Class::Body, public, name, header)),
            None => None,
        }
    }

    /// What a dependent's `const` may run whose run may now differ: each `pub const fn` of both
    /// versions, and each `canon` declaration, handler but a `canon`'s and struct with drop glue
    /// code outside the package uses, whose interface is the same (`moved` holds each item whose
    /// interface moved, with its class) and whose run reaches an item whose text differs from
    /// the base's, `pub` and inline hints aside (a hint changes no run). The run's reach is the
    /// check's (`ConstGraph::run_reach`: callees, `const`s, the `canon` declarations of each
    /// trait named, a struct's drop glue). The unmarked ones are named since R-Comptime clause
    /// 10 lets another package's `const` run them.
    fn evaluated(&self, moved: &BTreeMap<Key, Class>) -> Vec<String> {
        let text = |v: &Version<'a>, key: &Key| {
            let i = *v.items.get(key)?;
            let text = print::item_text_unhinted(i);
            Some(
                text.strip_prefix("pub ")
                    .map_or(text.clone(), str::to_string),
            )
        };
        let key_of: BTreeMap<crate::syntax::ItemId, &Key> = (self.cur.items.iter())
            .map(|(k, i)| (i.span().item, k))
            .collect();
        let mut changed: BTreeMap<crate::syntax::ItemId, bool> = BTreeMap::new();
        let mut differs = |i: &crate::syntax::ItemId| {
            *changed.entry(*i).or_insert_with(|| {
                key_of
                    .get(i)
                    .is_some_and(|k| text(&self.base, k) != text(&self.cur, k))
            })
        };
        let graph = crate::check::ConstGraph::new(self.cur.prog);
        // A `canon`'s handler is named by its `canon` declaration.
        let canon_handlers: BTreeSet<&str> = (self.cur.items.values())
            .filter_map(|i| match i {
                ItemRef::Canon(c) => Some(c.handler.as_str()),
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        for (key, i) in &self.cur.items {
            let kept = || {
                self.base.items.contains_key(key)
                    && moved.get(key).is_none_or(|c| *c == Class::Body)
            };
            let used = || self.cur.counts(key) && kept();
            let name = match i {
                ItemRef::Fn(f)
                    if f.public
                        && self.base.written_pub(key)
                        && f.evaluable == Evaluable::Declared
                        && kept() =>
                {
                    self.cur.shown(f.span, &f.name)
                }
                ItemRef::Canon(c) if used() => {
                    let head = key.1.split(" = ").next().unwrap_or(&key.1);
                    self.cur.shown(c.span, head)
                }
                ItemRef::Handler(h) if !canon_handlers.contains(h.name.as_str()) && used() => {
                    self.cur.shown(h.span, &h.name)
                }
                ItemRef::Struct(s) if s.drop.is_some() && used() => {
                    format!("drop {}", self.cur.shown(s.span, &s.name))
                }
                _ => continue,
            };
            if graph.run_reach(i.span().item).iter().any(&mut differs) {
                out.push(name);
            }
        }
        out
    }

    /// `was`, an interface of the base whose key the current program has none of, as removed:
    /// `None` for a drop glue's, whose struct is compared as a declaration.
    fn removed(&self, was: &ItemInterface) -> Option<Moved> {
        if matches!(was.item, InterfaceItem::Drop(_)) {
            return None;
        }
        let header = self.base.shown(was.decl, &was.header);
        let key = interface_key(was);
        let name = self.base.shown(was.decl, &key.1);
        let public = self.base.counts(&key);
        Some(Moved::bare(Class::Removed, public, name, header))
    }
}

/// What differs between `base` and `cur`: the items, by class and then header, and the `pub`
/// functions a depender's `const` runs differently. Both programs are checked: `Err` is the
/// failure of the one that does not parse.
pub fn diff<'a>(base: &'a Analysis, cur: &'a Analysis) -> Result<Change, &'a Failure> {
    let pair = Pair::new(base, cur)?;
    let mut old_ifaces: BTreeMap<Key, &ItemInterface> = (base.printed_interfaces()?)
        .map(|i| (interface_key(i), i))
        .collect();
    let mut out = Vec::new();
    let mut moved_items: BTreeMap<Key, Class> = BTreeMap::new();
    for item in cur.printed_interfaces()? {
        let key = interface_key(item);
        let m = pair.interface(old_ifaces.remove(&key), item);
        if let Some(m) = &m {
            moved_items.insert(key, m.class);
        }
        out.extend(m);
    }
    for was in old_ifaces.into_values() {
        out.extend(pair.removed(was));
    }
    pair.declarations(&mut out);
    out.sort_by(|a, b| (a.class, &a.header).cmp(&(b.class, &b.header)));
    let evaluated = pair.evaluated(&moved_items);
    Ok(Change {
        moved: out,
        evaluated,
    })
}

/// The interface of `which` among those `an` prints.
fn interface_of<'a>(an: &'a Analysis, which: &InterfaceItem) -> Option<&'a ItemInterface> {
    an.printed_interfaces().ok()?.find(|i| i.item == *which)
}

/// How the item `which` of `cur` moved from `base`: `None` when `base` has it with the same
/// interface over the same body, or `cur` has no such item.
pub fn of_item<'a>(
    base: &'a Analysis,
    cur: &'a Analysis,
    which: &InterfaceItem,
) -> Result<Option<Moved>, &'a Failure> {
    let pair = Pair::new(base, cur)?;
    Ok(interface_of(cur, which).and_then(|item| pair.interface(interface_of(base, which), item)))
}

/// `which` as an item `an` has and nothing before it did.
pub fn added(an: &Analysis, which: &InterfaceItem) -> Option<Moved> {
    let item = interface_of(an, which)?;
    let header = an.shown(item.decl, &item.header);
    let name = an.shown(item.decl, &interface_key(item).1);
    Some(Moved::bare(Class::Added, item.public, name, header))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every class, each once: the match fails to build when a class is added without a row.
    fn all() -> [Class; 12] {
        let all = [
            Class::Removed,
            Class::Signature,
            Class::Changed,
            Class::Widened,
            Class::Ceiling,
            Class::Blanket,
            Class::Grant,
            Class::Narrowed,
            Class::Added,
            Class::Declaration,
            Class::Manifest,
            Class::Body,
        ];
        for c in all {
            match c {
                Class::Removed
                | Class::Signature
                | Class::Changed
                | Class::Widened
                | Class::Ceiling
                | Class::Blanket
                | Class::Grant
                | Class::Narrowed
                | Class::Added
                | Class::Declaration
                | Class::Manifest
                | Class::Body => {}
            }
        }
        all
    }

    /// Each class's compatibility, one row a class, in report order.
    #[test]
    fn every_class_has_its_compatibility() {
        use Compat::{Additive, Breaking, Internal};
        let want = [
            Breaking, Breaking, Breaking, Breaking, Breaking, Breaking, Breaking, Additive,
            Additive, Breaking, Internal, Internal,
        ];
        assert_eq!(all().len(), Class::Body as usize + 1);
        let got: Vec<Compat> = all().iter().map(|c| c.compat()).collect();
        assert_eq!(got, want);
    }

    fn moved(class: Class, public: bool, name: &str) -> Moved {
        Moved::bare(class, public, name.to_string(), format!("fn {name}"))
    }

    fn change(moved: &[Moved]) -> Change {
        Change {
            moved: moved.to_vec(),
            evaluated: Vec::new(),
        }
    }

    /// An item no caller outside its module was checked against is internal whatever its class,
    /// so a change of such items alone is internal and never raises one of `pub` items.
    #[test]
    fn a_private_item_never_raises_the_verdict() {
        let lib = Subject::Package("lib".to_string());
        let private: Vec<Moved> = all().iter().map(|&c| moved(c, false, "p")).collect();
        assert_eq!(change(&private).compat(), Compat::Internal);
        let mut with_added = private.clone();
        with_added.push(moved(Class::Added, true, "a"));
        let with_added = change(&with_added);
        let v = verdict(&with_added, &lib);
        assert_eq!(v.compat, Compat::Additive);
        assert_eq!(
            v.to_string(),
            "compatibility of package `lib`: additive (1 item: added `a`): a patch release before 1.0, a minor one from 1.0"
        );
    }

    /// The line names the first three items of the verdict's compatibility and counts the rest,
    /// then what a depender's ceiling must admit and the functions a `const` runs anew; no item
    /// differing is internal.
    #[test]
    fn the_verdict_names_three_items_and_the_bump() {
        let file = Subject::File("x.weir".to_string());
        let shown = |c: &Change| verdict(c, &file).to_string();
        let mut items = vec![
            moved(Class::Removed, true, "a"),
            moved(Class::Signature, true, "b"),
            moved(Class::Widened, true, "c"),
            moved(Class::Declaration, true, "d"),
            moved(Class::Added, true, "e"),
        ];
        assert_eq!(
            shown(&change(&items)),
            "compatibility of file `x.weir`: breaking (4 items: removed `a`, signature `b`, widened `c` and 1 more): a minor release before 1.0, a major one from 1.0"
        );
        assert_eq!(
            shown(&change(&items[1..4])),
            "compatibility of file `x.weir`: breaking (3 items: signature `b`, widened `c`, decl `d`): a minor release before 1.0, a major one from 1.0"
        );
        assert_eq!(
            shown(&change(&[])),
            "compatibility of file `x.weir`: internal (no item differs): a patch release"
        );
        let body = Change {
            moved: vec![moved(Class::Body, true, "f")],
            evaluated: ["f", "g", "h", "i"].map(String::from).to_vec(),
        };
        assert_eq!(
            shown(&body),
            "compatibility of file `x.weir`: internal (1 item: body `f`): a patch release; a dependent's `const` evaluating `f`, `g`, `h` and 1 more runs its new body"
        );
        let three = Change {
            evaluated: ["f", "g", "h"].map(String::from).to_vec(),
            ..body
        };
        assert!(
            shown(&three).ends_with("evaluating `f`, `g`, `h` runs its new body"),
            "{}",
            shown(&three)
        );
        items.push(Moved {
            admits: vec!["Net".to_string(), "Clock".to_string()],
            ..moved(Class::Ceiling, true, "s")
        });
        items.push(Moved {
            admits: vec!["Stdout".to_string()],
            ..moved(Class::Ceiling, false, "p")
        });
        assert!(
            shown(&change(&items)).ends_with("; a dependent's ceiling must admit `Clock`, `Net`"),
            "{}",
            shown(&change(&items))
        );
    }

    /// An inline hint edit is a `body` move (the item's text changed, what a caller checks
    /// against did not), and no `const` reaching a hinted function, itself or a callee, runs a
    /// new body for it (`evaluated` reads the text without hints), while a body edit of the
    /// same callee does.
    #[test]
    fn a_hint_edit_is_a_body_move_no_const_runs_anew() {
        let base = "fn helper(x: Int) -> Int { x +% 1 }\npub const fn f(x: Int) -> Int { helper(x) }\nfn main() -> Int { f(1) }\n";
        let hinted = (base.replace("fn helper", "#[inline(always)]\nfn helper"))
            .replace("pub const fn f", "#[inline]\npub const fn f");
        let edited = hinted.replace("x +% 1", "x +% 2");
        let diffed = |cur: &str| {
            let (was, now) = (
                crate::Analysis::new("x.w", base),
                crate::Analysis::new("x.w", cur),
            );
            let Ok(c) = diff(&was, &now) else {
                panic!("both versions check")
            };
            let moved: Vec<(Class, String)> = (c.moved.iter())
                .map(|m| (m.class, m.name.clone()))
                .collect();
            (moved, c.evaluated)
        };
        let body = |names: &[&str]| -> Vec<(Class, String)> {
            names.iter().map(|n| (Class::Body, n.to_string())).collect()
        };
        assert_eq!(diffed(&hinted), (body(&["helper", "f"]), Vec::new()));
        assert_eq!(
            diffed(&edited),
            (body(&["helper", "f"]), vec!["f".to_string()])
        );
    }

    /// A reached handler's clause hint names no item: the `struct inline` the program declares
    /// stays unreached while the handler a `pub fn`'s effect reaches (through its `canon`) is
    /// reached.
    #[test]
    fn a_clause_hint_reaches_no_item() {
        let src = "effect Show<T> { tail op show(x: T) -> Int; }\nhandler ShowInt for Show<Int> {\n    #[inline]\n    tail show(x: Int) { x }\n}\ncanon Show<Int> = ShowInt;\nstruct inline: forget { x: Int }\npub fn f[s: Show<Int>](x: Int) -> Int { s.show(x) }\nfn main() -> Int { with s = ShowInt { f[s](1) } }\n";
        let an = crate::Analysis::new("x.w", src);
        let Ok(v) = Version::new(&an) else {
            panic!("the program checks")
        };
        let reached: Vec<&str> = v.reach.iter().map(|k| k.1.as_ref()).collect();
        assert!(reached.contains(&"ShowInt"), "{reached:?}");
        assert!(!reached.contains(&"inline"), "{reached:?}");
    }

    /// A first `unsafe` grant is breaking; another grant, a removed one or another line is
    /// internal; the same lines are no move.
    #[test]
    fn a_manifest_moves_by_its_lines() {
        let class = |a: &str, b: &str| manifest(a, b).map(|m| (m.class, m.lost, m.gained));
        let plain = "package lib\n";
        let grant = "package lib\nunsafe fast\n";
        let lines = |l: &[&str]| l.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(class(plain, "package  lib # mine\n"), None);
        assert_eq!(
            class(plain, grant),
            Some((Class::Grant, lines(&[]), lines(&["unsafe fast"])))
        );
        let both = "package lib\nunsafe fast\nunsafe slow\n";
        assert_eq!(
            class(grant, both),
            Some((Class::Manifest, lines(&[]), lines(&["unsafe slow"])))
        );
        assert_eq!(
            class(grant, plain),
            Some((Class::Manifest, lines(&["unsafe fast"]), lines(&[])))
        );
    }
}
