//! The surface front end (docs/surface.md): parses `.weir` files into lossless trees, lowers
//! their typed view (`ast`) to Core W and inserts implicit drops and unwind guards. Every lowered
//! node keeps the span of the surface construct it comes from, counted from its item's surface
//! anchor, so the Core W checker's diagnostics render at surface positions.

pub mod ast;
pub mod core_nav;
pub mod cst;
pub mod drops;
pub mod fmt_spec;
pub mod format;
mod lazy;
pub mod lex;
pub mod lower;
pub mod nav;
pub mod parse;
mod partial;
mod poison;

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock};

use self::ast::Bodies;
#[cfg(test)]
pub(crate) use self::lower::VIEW_METHODS;
pub use self::lower::builtin_methods;
pub(crate) use self::lower::{ROUTES, Route, RouteKind};
use self::nav::Nav;
pub use self::partial::PartialTypes;
use crate::stdlib::{Embedded, FILES};
use crate::syntax::{
    BoundDecl, ExprId, FileId, Generated, ItemId, PackageOf, Program, Render, SourceMap, Span, Ty,
    rename,
};

/// The std module holding the inherent items of each prelude type that has any (surface.md §11,
/// decisions 4230, 4975, 10490). A surface program loads one as if its entry `use`d it, so
/// `o.is_none()`, `'a'.is_ascii()`, `x.pow(3)`, `f64::PI` and `ExitCode::FAILURE` need no `use`:
/// when a file of it outside std names a method or const of the type, whose names its `.iface`
/// lists (decision 8700), or with `StdLoad::Whole`. The integer types share `std::num`,
/// the floats `std::math`.
pub const PRELUDE_TYPE_MODULES: &[(&str, &[&str])] = &[
    ("Option", &[crate::stdlib::NAME, "option"]),
    ("Result", &[crate::stdlib::NAME, "result"]),
    ("char", &[crate::stdlib::NAME, "char"]),
    ("Str", &[crate::stdlib::NAME, "str"]),
    ("ExitCode", &[crate::stdlib::NAME, "process"]),
    ("u8", &[crate::stdlib::NAME, "num"]),
    ("u16", &[crate::stdlib::NAME, "num"]),
    ("u32", &[crate::stdlib::NAME, "num"]),
    ("u64", &[crate::stdlib::NAME, "num"]),
    ("usize", &[crate::stdlib::NAME, "num"]),
    ("i8", &[crate::stdlib::NAME, "num"]),
    ("i16", &[crate::stdlib::NAME, "num"]),
    ("i32", &[crate::stdlib::NAME, "num"]),
    ("i64", &[crate::stdlib::NAME, "num"]),
    ("isize", &[crate::stdlib::NAME, "num"]),
    ("Int", &[crate::stdlib::NAME, "num"]),
    ("f32", &[crate::stdlib::NAME, "math"]),
    ("f64", &[crate::stdlib::NAME, "math"]),
];

/// The std modules every surface program loads besides `PRELUDE_TYPE_MODULES`: `std::slice`,
/// whose functions the view sugar (`v[i]` on a `Slice`, `a.iter()`, `&a[lo..hi]`, `for x in s`)
/// calls, so those forms need no `use` (R-Array); `std::cmp`, whose `Eq` and `Ord` the
/// comparison operators name (decision 4294); and `std::tuple`, whose structs the tuple types,
/// literals and patterns are (decision 4486).
pub(crate) const IMPLICIT_STD_MODULES: &[&[&str]] = &[
    &[crate::stdlib::NAME, "slice"],
    &[crate::stdlib::NAME, "cmp"],
    &[crate::stdlib::NAME, "tuple"],
];

/// The std module an interpolated literal's string functions are in (decision 9276).
const INTERP_MODULE: &[&str] = &[crate::stdlib::NAME, "string"];

/// The module of the prelude's `#[builtin]` declarations (surface.md §3), which no `use` line
/// reaches and only a whole-std load reads, so hover and `weir query` find them.
const PRELUDE_MODULE: &[&str] = &[crate::stdlib::NAME, crate::stdlib::PRELUDE];

/// Whether a file outside std writes an interpolated literal, `f"…"`.
fn interpolates(ld: &Loading<'_>) -> bool {
    let mut found = false;
    for (f, tree) in ld.loaded.files.iter().zip(&ld.loaded.trees) {
        if !crate::stdlib::is_std(Path::new(&f.name)) {
            (tree.node).each_token(&mut |t| found |= matches!(t.kind, lex::TokenKind::Interp(_)));
        }
    }
    found
}

/// The std module whose functions are methods of a byte view (`b.find(x)`, `b.lines()`):
/// loaded as [`INTERP_MODULE`] is, only for a program that writes one of their names after a
/// `.`, so no other's load set grows.
const BYTES_MODULE: &[&str] = &[crate::stdlib::NAME, "bytes"];

/// Whether a file outside std writes, after a `.`, the name of a function of `std::bytes` (its
/// committed `.iface`'s) that is a method of a byte view (`lower::byte_method`), as `written`
/// read them.
fn names_byte_method(written: Option<&lazy::Written>) -> bool {
    let Some(written) = written else {
        return false;
    };
    let iface = Path::new(crate::stdlib::ROOT).join("bytes.iface");
    let text = crate::stdlib::file(&iface).expect("std::bytes' .iface");
    (text.lines()).any(|l| {
        (l.strip_prefix("pub fn "))
            .and_then(|r| r.split_once("__std__bytes"))
            .is_some_and(|(name, _)| written.methods.contains(name) && lower::byte_method(name))
    })
}

/// The std module a hole's `?` specification calls (decision 10600): loaded as
/// [`INTERP_MODULE`] is, only for a program that writes one, so no other's load set grows.
const DEBUG_MODULE: &[&str] = &[crate::stdlib::NAME, "debug"];

/// Whether a file outside std writes a hole whose specification is `Debug`'s, `{x:?}`.
fn shows_debug(ld: &Loading<'_>, sources: &SourceMap) -> bool {
    let mut found = false;
    for (f, tree) in ld.loaded.files.iter().zip(&ld.loaded.trees) {
        if !crate::stdlib::is_std(Path::new(&f.name))
            && let Some(text) = sources.text(f.id)
        {
            tree.node.each_token(&mut |t| {
                found |= t.kind == lex::TokenKind::FmtSpec && t.text(text).ends_with('?')
            });
        }
    }
    found
}

named_enum! {
    /// Surface elaboration rules (surface.md §12).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum SRule {
        Parse => "S-Parse",
        Name => "S-Name",
        Cap => "S-Cap",
        Type => "S-Type",
        Match => "S-Match",
        Unwind => "S-Unwind",
        Coherence => "S-Coherence",
        Module => "S-Module",
        Test => "S-Test",
        Unsafe => "S-Unsafe",
        Builtin => "S-Builtin",
        EffectGeneric => "S-EffectGeneric",
        Inline => "S-Inline",
        UnusedVar => "S-UnusedVar",
        UnusedImport => "S-UnusedImport",
        UnusedMut => "S-UnusedMut",
        UnusedItem => "S-UnusedItem",
    }
}

impl fmt::Display for SRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// How far a program got, which decides the warnings reported of it (design decision 91,
/// surface.md §12 "Which warnings a program with errors reports").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Lowering reported an error (or parsing did).
    LoweringFailed,
    /// Lowered; the check or the package pass reported an error.
    CheckRejected,
    /// Lowered and checked, no error.
    Accepted,
    /// Lowered and not checked: `weir elaborate`, `weir run --unchecked`.
    Unchecked,
}

impl SRule {
    /// Whether a warning of this rule is reported of a program judged `v`: an unused import's
    /// use may be in code lowering could not resolve, and an item a rejected or unchecked
    /// program reaches from no root may be what fixing its error calls (an unconsumed `tx` and
    /// the `rollback` that would consume it).
    pub fn warns(self, v: Verdict) -> bool {
        match self {
            SRule::UnusedImport => v != Verdict::LoweringFailed,
            SRule::UnusedItem => v == Verdict::Accepted,
            SRule::Match | SRule::UnusedVar | SRule::UnusedMut => true,
            SRule::Parse
            | SRule::Name
            | SRule::Cap
            | SRule::Type
            | SRule::Unwind
            | SRule::Coherence
            | SRule::Module
            | SRule::Test
            | SRule::Unsafe
            | SRule::Builtin
            | SRule::EffectGeneric
            | SRule::Inline => true,
        }
    }
}

/// A surface diagnostic; `span` is absolute in its surface file (`ItemId::FILE`).
#[derive(Clone, Debug, PartialEq)]
pub struct SurfaceError {
    pub rule: SRule,
    pub span: Span,
    pub msg: String,
    /// The edit that removes it, where one is known (surface.md §12): `S-Cap`'s row atom, the
    /// rewrite a message names.
    pub fix: Option<Box<EditFix>>,
    /// `S-Cap` at a call: the message names the callee whose row needs the capability, the
    /// innermost call's, so no enclosing call names another.
    pub at_call: bool,
    /// `S-Cap` no row atom answers: what to write instead, said after the rest of the message.
    pub advice: Option<String>,
    /// The other places the message is about, each with what it is there (a `note:` line): the
    /// declaration or import a second binding of one name collides with; an `S-Cap`'s other
    /// uses of the capability its unit lacks (`Lack`).
    pub notes: Vec<(Span, String)>,
    /// What an editor marks its range as: code that does nothing, faded (a warning of
    /// `lower::unused`).
    pub tag: Option<crate::diagnostics::Tag>,
    /// `S-Cap` for a capability its unit lacks: what `fold_lacks` reports once per unit and
    /// capability.
    pub lack: Option<Box<Lack>>,
}

impl SurfaceError {
    pub fn new(rule: SRule, span: Span, msg: impl Into<String>) -> SurfaceError {
        SurfaceError {
            rule,
            span,
            msg: msg.into(),
            fix: None,
            at_call: false,
            advice: None,
            notes: Vec::new(),
            tag: None,
            lack: None,
        }
    }
}

/// A capability the code of one unit lacks at a use (surface.md §12 "One `S-Cap` per unit and
/// capability"): the unit is the code whose capability list one fix edits, a function's body (its
/// `with` blocks included), a closure literal's, a handler's or trait impl's clauses together, or
/// another body, so every use there of one capability is answered by one fix or one advice.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Lack {
    /// The item lowered, and the closure literal the use is in, when it is in one.
    pub unit: (ItemId, Option<Span>),
    /// The capability, as a message names it (`Alloc`, `std::cmp::Eq<f64>`).
    pub cap: String,
    /// The region it serves, for a region effect's.
    pub region: Option<String>,
    /// Whether the unit's limit excludes it, which the message says instead of a fix.
    pub limited: bool,
    /// How the message names the unit (`` `build` ``, `this closure`), when it can.
    pub unit_name: Option<String>,
    /// What needs it at the use: the callee whose row does, at a call; the op, at a perform.
    pub by: Option<String>,
}

/// What two uses of a capability their unit lacks share to be one diagnostic (`Lack`).
type LackKey = ((ItemId, Option<Span>), String, Option<String>, bool);

impl Lack {
    fn key(&self) -> LackKey {
        let (cap, region) = (self.cap.clone(), self.region.clone());
        (self.unit, cap, region, self.limited)
    }
}

/// `errors` with every use of a capability its unit lacks folded into one `S-Cap`, at the use
/// first in the text, in the place of the first reported: its message says how many other uses
/// need the capability, each of them a note, and its fix or advice is the unit's one. Two
/// reports of one place are one use (an interpolated literal's calls).
pub(crate) fn fold_lacks(errors: Vec<SurfaceError>) -> Vec<SurfaceError> {
    if !errors.iter().any(|e| e.lack.is_some()) {
        return errors;
    }
    let mut groups: Vec<Vec<SurfaceError>> = Vec::with_capacity(errors.len());
    let mut at: HashMap<LackKey, usize> = HashMap::new();
    for e in errors {
        match e.lack.as_deref().map(Lack::key) {
            Some(k) => match at.get(&k) {
                Some(&i) => groups[i].push(e),
                None => {
                    at.insert(k, groups.len());
                    groups.push(vec![e]);
                }
            },
            None => groups.push(vec![e]),
        }
    }
    groups.into_iter().map(fold_uses).collect()
}

/// One unit's uses of one capability it lacks, as one `S-Cap` (`fold_lacks`).
fn fold_uses(mut uses: Vec<SurfaceError>) -> SurfaceError {
    if uses.len() == 1 {
        return uses.pop().expect("one use");
    }
    uses.sort_by_key(|e| (e.span.file, e.span.lo, e.span.hi));
    uses.dedup_by_key(|e| e.span);
    let mut uses = uses.into_iter();
    let mut first = uses.next().expect("a use");
    let others: Vec<SurfaceError> = uses.collect();
    if others.is_empty() {
        return first;
    }
    let lack = first.lack.as_deref().expect("a lack");
    let n = others.len();
    let (noun, verb) = match n {
        1 => ("use", "needs"),
        _ => ("uses", "need"),
    };
    let unit = (lack.unit_name.as_ref()).map_or(String::new(), |u| format!(" in {u}"));
    // As a row writes it: `Alloc in r` for one serving a region other than the ambient one.
    let cap = match &lack.region {
        Some(r) => format!("{} in {r}", lack.cap),
        None => lack.cap.clone(),
    };
    first.msg = format!("{}; {n} other {noun}{unit} {verb} `{cap}` too", first.msg);
    for e in &others {
        let note = match e.lack.as_deref().and_then(|l| l.by.as_deref()) {
            Some(f) => format!("`{f}` needs `{cap}` here too"),
            None => format!("`{cap}` is needed here too"),
        };
        first.notes.push((e.span, note));
    }
    if first.fix.is_none() {
        first.fix = others.into_iter().find_map(|e| e.fix);
    }
    first
}

/// What `S-Name` says of a limit written on an extern, in its row or after `within` (the
/// owner's sentences, round r12553).
pub const EXTERN_TAKES_NO_LIMIT: &str =
    "an extern's row names effects and takes no limit: limit its callers";

/// Edits to the user's file that remove a surface error: each replaces its span's text (an
/// empty span inserts). `applicable` only when the edit preserves behaviour (design §9).
#[derive(Clone, Debug, PartialEq)]
pub struct EditFix {
    pub title: String,
    pub applicable: bool,
    pub edits: Vec<(Span, String)>,
}

impl EditFix {
    /// One edit, replacing `span` with `text`.
    pub fn one(title: String, applicable: bool, span: Span, text: String) -> EditFix {
        EditFix {
            title,
            applicable,
            edits: vec![(span, text)],
        }
    }
}

/// Where an atom is added to a function's row: after its last atom; with no row, after its
/// result type when `requires`, `ensures` or `where` follows it, else before its body's `{`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum RowEnd {
    Atom(Span),
    Result(Span),
    Body(Span),
}

/// Who depends on a function's row: nothing outside the program, the published interface of
/// a `pub fn`, or the root's grant to `main`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exposure {
    Private,
    Pub,
    Main,
}

impl SurfaceError {
    /// The message as the program's author reads it (`syntax::rename`): `std::time::Clock`,
    /// not its Core W name `Clock__std__time` (decision 1531).
    pub fn message(&self, sm: &SourceMap) -> String {
        let msg = match &self.advice {
            Some(advice) => std::borrow::Cow::Owned(format!("{}; {advice}", self.msg)),
            None => std::borrow::Cow::Borrowed(self.msg.as_str()),
        };
        rename(sm, self.span, &msg).into_owned()
    }
}

impl Render for SurfaceError {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: error[{}]: {}",
            sm.at(self.span),
            self.rule,
            self.message(sm)
        )
    }
}

/// One error per line.
impl Render for [SurfaceError] {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, e) in self.iter().enumerate() {
            if i > 0 {
                writeln!(f)?;
            }
            e.render(sm, f)?;
        }
        Ok(())
    }
}

/// The type of every expression `lower` emitted: per item, each of its expressions by its
/// `ExprId::local`, which `lower` numbers densely and implicit drops continue, and which of them
/// are the values of surface expressions (`Values`). A program lowered over std's lowering
/// reads std's items' from it (`base`), never writing them: an item it adds to (a copy's
/// implicit drops) is copied first.
#[derive(Default)]
pub struct ExprTypes {
    base: Option<Arc<ExprTypes>>,
    own: Vec<Vec<Ty>>,
    /// Per item of `own`, the expressions `Values` marks.
    values: Vec<lower::Bits>,
}

/// Which Core W expressions are the values of the surface expressions lowered to them, by id:
/// of the expressions sharing a surface expression's span (the operands, adapters, drops and
/// arms elaboration makes there), the one lowering that expression gave as its result. Only an
/// expression the program wrote is marked: a node the sugar builds (`ast::ExprKind::Prim`, such
/// as an f-string's `formatted` call at its hole or an array literal's store, and `Lowered`,
/// such as a comparison's pre-built borrow) and an adapter around an operand (`&mut x` of a
/// receiver, whose operand is not strictly inside its span) neither claim their span nor are
/// marked; what lowers under a claim of its own span (the sugar of a written expression, or
/// what the sugar lowers at a span of its own, a slice pattern's length, a `let` pattern's
/// `match`) is not marked either, nor is a chunk loop's value, whose span its binder's first
/// read shares. A pattern, an assignment's target and a place under a borrow have no mark.
#[derive(Clone, Default)]
pub struct Values {
    base: Option<Arc<ExprTypes>>,
    /// Per item, its marks, or `None` where they are `base`'s.
    own: Vec<Option<lower::Bits>>,
}

impl fmt::Debug for Values {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Values").finish_non_exhaustive()
    }
}

impl Values {
    /// Whether `id` is the value of the surface expression at its span.
    pub fn of(&self, id: ExprId) -> bool {
        match self.own.get(id.item.index()) {
            Some(Some(own)) => own.contains(id.local),
            _ => (self.base.as_ref()).is_some_and(|b| b.is_value(id)),
        }
    }
}

/// How an editor ranks the Core W expressions sharing one span, best last: a marked value
/// (`Values`) over an unmarked expression, then a type that is not `!` (a `?`'s error arm, a
/// `return`), then of marked ones the last built (a written operand the sugar evaluates again),
/// of unmarked ones the first built. Where nothing is marked (a pattern, an assignment's
/// target, a place under a borrow, every span of a Core W program) the first built is what the
/// program's own code reads there (the scrutinee's part a pattern tests, the place before its
/// old value's drop): the match compiler's tests, an arm's continuation and a drop come later.
/// `query::widest`, `query::innermost` and `PartialTypes` all rank by it.
pub fn value_rank(marked: bool, id: ExprId, ty: &Ty) -> impl Ord + use<> {
    let built = match marked {
        true => Built::Last(id),
        false => Built::First(Reverse(id)),
    };
    (marked, *ty != Ty::Never, built)
}

/// `value_rank`'s order by build: the first built of unmarked expressions, the last of marked.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Built {
    First(Reverse<ExprId>),
    Last(ExprId),
}

impl ExprTypes {
    /// The types of a lowering over `base`, std's.
    pub(crate) fn over(base: Arc<ExprTypes>) -> ExprTypes {
        debug_assert!(base.base.is_none(), "std's types have no base");
        ExprTypes {
            base: Some(base),
            own: Vec::new(),
            values: Vec::new(),
        }
    }

    /// The marks of `Values`, the types dropped.
    pub(crate) fn into_values(self) -> Values {
        let own = (self.own.iter().zip(self.values))
            .map(|(tys, v)| (!tys.is_empty()).then_some(v))
            .collect();
        Values {
            base: self.base,
            own,
        }
    }

    /// Whether `id` is the value of the surface expression at its span (`Values`).
    pub fn is_value(&self, id: ExprId) -> bool {
        let i = id.item.index();
        match self.own.get(i).filter(|t| !t.is_empty()) {
            Some(_) => self.values[i].contains(id.local),
            None => (self.base.as_ref()).is_some_and(|b| b.is_value(id)),
        }
    }

    fn of_base(&self, item: ItemId) -> &[Ty] {
        (self.base.as_ref()).map_or(&[], |b| b.own.get(item.index()).map_or(&[], Vec::as_slice))
    }

    fn item_mut(&mut self, item: ItemId) -> &mut Vec<Ty> {
        let i = item.index();
        self.grow(i);
        if self.own[i].is_empty() {
            let base = (self.base.as_ref()).filter(|b| b.own.get(i).is_some_and(|t| !t.is_empty()));
            if let Some(b) = base {
                self.own[i] = b.own[i].clone();
                self.values[i] = b.values[i].clone();
            }
        }
        &mut self.own[i]
    }

    fn grow(&mut self, i: usize) {
        if self.own.len() <= i {
            self.own.resize_with(i + 1, Vec::new);
            self.values.resize_with(i + 1, Default::default);
        }
    }

    /// Records `tys`, the types of item `item`'s expressions in order, and `values`, those of
    /// them that are the values of surface expressions.
    pub fn set_item(&mut self, item: ItemId, tys: Vec<Ty>, values: lower::Bits) {
        let i = item.index();
        self.grow(i);
        self.own[i] = tys;
        self.values[i] = values;
    }

    /// Records `ty` for `id`, the next expression of its item.
    pub fn push(&mut self, id: ExprId, ty: Ty) {
        let tys = self.item_mut(id.item);
        debug_assert_eq!(
            tys.len(),
            id.local as usize,
            "expressions are typed in order"
        );
        tys.push(ty);
    }

    pub fn get(&self, id: ExprId) -> Option<&Ty> {
        match self.own.get(id.item.index()).filter(|t| !t.is_empty()) {
            Some(own) => own.get(id.local as usize),
            None => self.of_base(id.item).get(id.local as usize),
        }
    }
}

impl std::ops::Index<ExprId> for ExprTypes {
    type Output = Ty;

    fn index(&self, id: ExprId) -> &Ty {
        self.get(id).expect("every lowered expression is typed")
    }
}

/// Where the files of `use`d modules come from (surface.md §11).
pub trait Loader {
    fn load(&self, path: &std::path::Path) -> Option<String>;

    /// The package the files in `dir` belong to; `None`, the default, outside every package.
    fn package(&self, _dir: &Path) -> Option<PackageRoot> {
        None
    }

    /// Whether the file at `path` is a doc test's program (`doc::test`): its package's root
    /// `main`, which no manifest line grants `unsafe` (S-Unsafe). `false`, the default, for
    /// every file of every other load.
    fn doc_test(&self, _path: &Path) -> bool {
        false
    }
}

/// How a program is analysed, whatever its files are read from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoadOptions {
    /// A std module is read as a header (§11): its consumers are checked against its committed
    /// `pub fn` entries, whose bodies, and those of the functions nothing kept reaches, are not
    /// loaded. What a check reads, not a run or a build, which need every body. Another
    /// package's module is loaded whole either way: its `.iface` may be stale, and a check
    /// reports what a run would.
    pub headers: bool,
    /// The program is checked as a library, which needs no `main` (`weir check --lib`).
    pub library: bool,
    /// What of std is loaded and elaborated.
    pub std: StdLoad,
    /// What a program whose lowering fails keeps beside its errors.
    pub partial: Partial,
}

/// What of std a surface program outside std loads and elaborates (§11): std's own modules, as
/// the entry, and a Core W file's `use` lines load all of it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StdLoad {
    /// The modules the program names (decision 8700), a prelude-type module and a line of
    /// `LAZY_STD_USES` only when it names an item that reaches it, and of their items those
    /// the program reaches (decision 11040): no verdict reads more.
    #[default]
    Reached,
    /// The modules the program names, every item of them: what the reach is tested against.
    Named,
    /// Every prelude-type module, `std::prelude` and every std `use` line, every item: what
    /// lists or answers about std's items needs (`weir doc`, `weir query`, the LSP's completion).
    Whole,
}

/// What a program whose lowering fails keeps of it beside its errors (§8 "Partial types").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Partial {
    /// Nothing: no verdict, run or build reads it.
    #[default]
    Dropped,
    /// The types its inference had settled (`Elaboration::partial`), which an editor shows.
    Kept,
}

/// How a program outside std loading all of it (`StdLoad::Whole`) lowers std's embedded
/// modules (§11 "Std lowered once").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StdLowering {
    /// Over the base the process keeps while an analysis holds it (`lower::StdBase`).
    #[default]
    Kept,
    /// First, as a set of their own in the program's environment: the trivial reference a
    /// lowering over a base equals (tests/std_base.rs).
    First,
}

/// Loads no file: what a program analysed without a loader reaches, the embedded std aside.
pub struct NoFiles;

impl Loader for NoFiles {
    fn load(&self, _: &std::path::Path) -> Option<String> {
        None
    }
}

/// The manifest's file name.
pub const MANIFEST: &str = "weir.pkg";

/// A directory's place in its package (§11): the package's name, the package's root directory
/// written from the directory as it was given, the directory's path from that root, the
/// modules the manifest permits `unsafe` in (`unsafe <path>` lines, paths under the root), and
/// where each of its dependencies is read from, by name (`dep` lines, decision 4100).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageRoot {
    pub name: String,
    pub root: PathBuf,
    pub sub: Vec<String>,
    pub unsafe_modules: Vec<Vec<String>>,
    pub deps: BTreeMap<String, DepRoot>,
}

/// Where a package's `use <dep>::…` paths load from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DepRoot {
    /// The dependency's root directory.
    Dir(PathBuf),
    /// A git revision `weir fetch` has not put in the cache.
    Unfetched,
}

/// A package file whose module its manifest does not permit `unsafe` in (S-Unsafe, §11): its
/// package and its module path under the package's root; or a doc test's program, which no
/// manifest line can permit it in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsafeDenied {
    pub package: String,
    pub module: Vec<String>,
    /// The file is a doc test's program (`Loader::doc_test`), its package's root `main`.
    pub doc_test: bool,
}

impl UnsafeDenied {
    /// What S-Unsafe says of an `unsafe` form `what` in the file.
    pub fn message(&self, what: &str) -> String {
        match self.doc_test {
            true => format!(
                "a doc test's block, its package's `main`, may not contain {what}: no manifest line grants a block `unsafe`, so write it in a module that `weir.pkg` permits and call that"
            ),
            false => unsafe_denied(&self.package, &self.module, what),
        }
    }
}

/// What S-Unsafe says when module `module` of package `package` uses an `unsafe` form `what`
/// its manifest does not permit.
pub fn unsafe_denied(package: &str, module: &[String], what: &str) -> String {
    let path = module.join("::");
    format!(
        "module `{package}::{path}` may not contain {what}: its package's {MANIFEST} permits `unsafe` per module, so add the line `unsafe {path}`"
    )
}

/// One surface file of a program; its text is in the `SourceMap`.
#[derive(Clone, Debug)]
pub struct SourceFile {
    pub id: FileId,
    pub name: String,
    /// Its module path (§11); empty for the entry, the root module.
    pub module: Vec<String>,
    /// The file each of its `use` paths loads, and each module a path it writes from `std` or
    /// a dependency's name reaches (`rooted`).
    pub uses: HashMap<Vec<String>, FileId>,
    /// Each path outside its `use` lines that starts at a root, `std` or a dependency's name,
    /// and reaches a module (§11 "Rooted paths"), its module loaded as a `use` of it would: the
    /// root and the path's span.
    pub rooted: Vec<(String, Span)>,
    /// The names of its package's dependencies, which a path may start at as at `std`.
    pub deps: Vec<String>,
    /// A header (§11): a module of the embedded std, in a program of another package, read for
    /// its declarations and its committed `pub fn` entries; the bodies its consumers' check
    /// needs none of are not loaded.
    pub header: bool,
    /// `Some` when the file is in a package whose manifest does not permit `unsafe` in its
    /// module: each `unsafe` form in it is S-Unsafe.
    pub unsafe_denied: Option<UnsafeDenied>,
}

/// An item as a surface program names it from its root module (§10–§11): `f`, `m::f`, `T::m`,
/// `m::T::m`, with `m` the module's path (`SourceFile::module`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemPath(pub Vec<String>);

impl ItemPath {
    /// `a::b::c`; `None` unless every segment is an identifier.
    pub fn parse(s: &str) -> Option<ItemPath> {
        let ident = |seg: &str| {
            let mut cs = seg.chars();
            cs.next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
        };
        let segs: Vec<String> = s.split("::").map(str::to_string).collect();
        segs.iter().all(|s| ident(s)).then_some(ItemPath(segs))
    }
}

impl fmt::Display for ItemPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("::"))
    }
}

/// The Core W name of every item and inherent method of a surface program by its path, and the
/// path of each: the map elaboration applies (§10–§11), which lowering builds.
#[derive(Clone, Debug, Default)]
pub struct ItemPaths {
    core: BTreeMap<ItemPath, String>,
    path: BTreeMap<String, ItemPath>,
}

impl ItemPaths {
    pub(crate) fn insert(&mut self, path: ItemPath, core: String) {
        self.path.insert(core.clone(), path.clone());
        self.core.insert(path, core);
    }

    /// The Core W name of the item at `path`.
    pub fn core(&self, path: &ItemPath) -> Option<&str> {
        self.core.get(path).map(String::as_str)
    }

    /// The path of Core W item `core`; `None` for items elaboration synthesized.
    pub fn path(&self, core: &str) -> Option<&ItemPath> {
        self.path.get(core)
    }

    /// Each Core W name with its path.
    fn by_core(&self) -> impl Iterator<Item = (&String, &ItemPath)> {
        self.path.iter()
    }
}

/// What lowering recorded for messages to name what it generated (§12), as `Names` keeps it.
#[derive(Clone, Debug, Default)]
pub struct NameRecords {
    /// Where an attribute is inserted in each surface `handler` item, by its Core W name.
    pub handler_attr_at: BTreeMap<String, ast::AttrAt>,
    /// Per Core W item, each capability name elaboration generated in it, with the surface
    /// path of the handler or trait it is an instance of.
    pub caps: BTreeMap<ItemId, Vec<(String, String)>>,
    /// Each local's Core W name that differs from its surface name, with that name.
    pub locals: BTreeMap<String, String>,
    /// Each effect's `default` by its Core W name (§3), which Core W has no form for.
    pub effect_defaults: BTreeMap<String, BoundDecl>,
    /// Per Core W item, the locals and calls elaboration generated in it (§12).
    pub generated: BTreeMap<ItemId, Vec<lower::Made>>,
    /// Each item an effect-generic handler elaborated to (§3), with what messages name it by:
    /// `H::_` for its generic clause, `H::<X>` and `H::<X>::op` for an instance's handlers.
    pub generated_items: BTreeMap<String, String>,
    /// Each `const` elaboration names (`ast::Lifted`): one lifted out of an expression written
    /// in place (§10), whose value the items using it write, or a `const _`, which nothing can
    /// name; neither is an item of the program's interface.
    pub lifted: BTreeSet<String>,
    /// Per copy of an item generic in an associated row, its spans all at the site that
    /// instantiates it, the note naming the item and its rows (design decision 74).
    pub copy_notes: BTreeMap<ItemId, String>,
    /// Per function, the fix that adds `Panic` to its row (`S-Cap`'s), which an R-OverflowFact
    /// in its body offers.
    pub panic_rows: BTreeMap<ItemId, EditFix>,
}

/// The Core W name of every item and inherent method of a surface program, by its path: the
/// map elaboration applies (§10–§11), kept for clients that take or print surface names; and
/// the names elaboration resolved or generated, where they are written.
#[derive(Clone, Debug, Default)]
pub struct Names {
    paths: ItemPaths,
    /// Variants of a module's enums, which have no item path but are renamed as its items.
    variants: BTreeMap<String, ItemPath>,
    /// Per file, each path it imports (`use m::{a}`, `use m;`) with the name it binds, where
    /// they differ (`SourceMap::set_names`, decision 2500).
    imports: HashMap<FileId, Vec<(String, String)>>,
    records: NameRecords,
    exposure: Shown,
}

/// What a surface program shows outside each module (§11), by Core W name. Core W keeps `pub`
/// on functions and constants only, so this is where a type's, effect's, handler's or field's
/// visibility is still known.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shown {
    /// Each item written `pub`, and each named `impl`.
    pub items: BTreeSet<String>,
    /// Each struct with fields not written `pub`, with those fields in declaration order.
    pub private_fields: BTreeMap<String, Vec<String>>,
}

impl Names {
    /// Whether `core` is a `const` elaboration named (`ast::Lifted`, `NameRecords`).
    pub fn lifted(&self, core: &str) -> bool {
        self.records.lifted.contains(core)
    }

    /// Whether `item` is a copy relocated to the site instantiating it, every span of it that
    /// site's (`SourceMap::copy_note`).
    pub(crate) fn relocated(&self, item: ItemId) -> bool {
        self.records.copy_notes.contains_key(&item)
    }

    pub(crate) fn new(
        paths: ItemPaths,
        variants: BTreeMap<String, ItemPath>,
        imports: HashMap<FileId, Vec<(String, String)>>,
        records: NameRecords,
        exposure: Shown,
    ) -> Names {
        Names {
            paths,
            variants,
            imports,
            records,
            exposure,
        }
    }

    /// What the program shows outside each module.
    pub fn exposure(&self) -> &Shown {
        &self.exposure
    }

    /// Per file, each path it imports with the name it binds.
    fn imports(&self) -> &HashMap<FileId, Vec<(String, String)>> {
        &self.imports
    }

    /// Each path file `file` imports with the name it binds, where they differ.
    pub fn imports_of(&self, file: FileId) -> &[(String, String)] {
        self.imports.get(&file).map_or(&[], Vec::as_slice)
    }

    /// The Core W name of the item at `path`.
    pub fn core(&self, path: &ItemPath) -> Option<&str> {
        self.paths.core(path)
    }

    /// Where an attribute is inserted in surface `handler` item `core` (an `impl` has none).
    pub fn handler_attr_at(&self, core: &str) -> Option<ast::AttrAt> {
        self.records.handler_attr_at.get(core).copied()
    }

    /// The fix that adds `Panic` to the row of the function lowered as `item`, if it has none.
    pub fn panic_row_fix(&self, item: ItemId) -> Option<&EditFix> {
        self.records.panic_rows.get(&item)
    }

    /// The `default` effect `core` declares, the bound a bare atom of it takes (§3).
    pub fn effect_default(&self, core: &str) -> Option<&BoundDecl> {
        self.records.effect_defaults.get(core)
    }

    /// Gives `sources` what messages name per Core W item: each capability name elaboration
    /// generated in it (as the surface path of the handler or trait it is an instance of), its
    /// copy note, and the locals and calls elaboration generated in it.
    fn annotate(&self, sources: &mut SourceMap) {
        for (&item, caps) in &self.records.caps {
            sources.set_locals(item, caps.to_vec());
        }
        for (&item, note) in &self.records.copy_notes {
            sources.set_copy_note(item, note.clone());
        }
        for (&item, made) in &self.records.generated {
            let named = generated_names(sources, made);
            sources.set_generated(item, named);
        }
    }

    /// Each Core W name that differs from the surface path of its item or variant, or from the
    /// name of its local, with that path or name: what diagnostics of the elaborated program
    /// render in its place (§12).
    pub fn renamed(&self) -> impl Iterator<Item = (String, String)> + '_ {
        let items = (self.paths.by_core().chain(&self.variants))
            .map(|(core, p)| (core.clone(), p.to_string()))
            .filter(|(core, p)| core != p);
        let generated = self.records.generated_items.iter();
        let items = items.chain(generated.map(|(c, s)| (c.clone(), s.clone())));
        items.chain((self.records.locals.iter()).map(|(c, s)| (c.clone(), s.clone())))
    }
}

/// A surface program elaborated: its files (the entry first, `FileId::ENTRY`, then each module
/// in load order), the Core W names when lowering succeeded, its navigation index, its
/// lowering's warnings and, when lowering failed, what its inference had settled.
#[derive(Clone, Debug)]
pub struct Elaboration {
    pub files: Vec<SourceFile>,
    pub names: Option<Names>,
    /// The navigation index of the lowered program; empty when lowering did not run.
    pub nav: Arc<Nav>,
    /// What the lowering reports that changes nothing it elaborates or accepts (design decision
    /// 91): an arm no value reaches. Each once, in report order; none when lowering did not run.
    pub warnings: Vec<SurfaceError>,
    /// The types of the program's expressions when its lowering failed (§8 "Partial types"):
    /// what an editor shows until it elaborates again. Empty otherwise.
    pub partial: PartialTypes,
    /// Which of the elaborated program's expressions are its surface expressions' values (§8
    /// "Partial types"), which an editor's type at a span reads. Empty when it did not elaborate.
    pub values: Values,
    /// The base of std's lowering the program was lowered over, which it keeps alive for the
    /// next analysis of its process (`lower::StdBase::cached`).
    pub(crate) base: Option<lower::KeptBase>,
}

impl Elaboration {
    /// The base of std's lowering the program was lowered over: a holder keeps it alive.
    #[doc(hidden)]
    pub fn std_base(&self) -> Option<&lower::KeptBase> {
        self.base.as_ref()
    }
}

/// Elaborates the program whose entry file is `entry_path` with text `entry_src`, loading the
/// modules it `use`s through `loader` (surface.md §1), which answers for std's files too
/// (`package::Std` wraps a caller's loader so). `sources` gains the prelude, the surface
/// files, the anchor of each lowered item and the names messages show for renamed items; the
/// program, prelude included, is returned when elaboration succeeds, else the surface errors
/// that prevented it and what of the program is still checked.
pub fn elaborate(
    entry_path: &str,
    entry_src: &str,
    loader: &dyn Loader,
    sources: &mut SourceMap,
    opts: LoadOptions,
) -> (Elaboration, Result<Program, Rejected>) {
    let kept = (StdLowering::Kept, None);
    elaborate_with(entry_path, entry_src, loader, sources, opts, kept)
        .unwrap_or_else(|_| unreachable!("uncancellable"))
}

/// Each set of std's modules this process lowered a base of (`lower::StdBase`), by their paths
/// under std, with whether they were read as headers and how many times the base was built.
#[doc(hidden)]
pub fn std_base_builds() -> Vec<(Vec<&'static str>, bool, usize)> {
    (lower::StdBase::builds().into_iter())
        .map(|(key, n)| {
            let names = key.modules.iter().map(|&k| FILES[k as usize].0).collect();
            (names, key.headers, n)
        })
        .collect()
}

/// `elaborate`, lowering std's modules as `lowering` says; `Err`, holding the base of std's
/// lowering another thread builds (`lower::StdBase`), when `cancel` becomes true while it waits.
pub fn elaborate_with(
    entry_path: &str,
    entry_src: &str,
    loader: &dyn Loader,
    sources: &mut SourceMap,
    opts: LoadOptions,
    (lowering, cancel): (StdLowering, Option<&AtomicBool>),
) -> Result<(Elaboration, Result<Program, Rejected>), lower::KeptBase> {
    let prelude = parsed_prelude(sources);
    let (elab, lowered, rest) = elaborate_files(
        entry_path,
        Root::Entry(entry_src),
        loader,
        sources,
        prelude,
        opts,
        (lowering, cancel),
    )?;
    let program = match lowered {
        Ok((mut program, committed)) => {
            program.interfaces = declare(&program, sources, &committed);
            program.interfaces.lib = opts.library;
            Ok(program)
        }
        Err(errors) => Err(Rejected { errors, rest }),
    };
    Ok((elab, program))
}

/// The prelude, parsed into `sources`: the one parse every program starts from (made once per
/// process, `prelude::prelude_into`).
pub(crate) fn parse_prelude(sources: &mut SourceMap) -> Program {
    crate::prelude::prelude_into(sources).clone()
}

/// The prelude, parsed into `sources` with its homes filled.
fn parsed_prelude(sources: &mut SourceMap) -> Program {
    crate::prelude::filled_prelude_into(sources).clone()
}

/// The files of a program in load order, each one's tree with whether it parsed without
/// errors, the directory its `use` paths start from and its package's dependencies, and the
/// syntax errors. A surface program's files are `FileId::User(1 + i)`, the entry first, and a
/// Core W file's modules `FileId::User(2 + i)`, beside its `USER`, `i` counting the files loaded
/// but embedded std modules, which have their own ids (`FileId::EMBEDDED`) unless one is the
/// entry; a Core W program's are registered as modules (its messages name items by their Core W
/// names).
#[derive(Default)]
struct Loaded {
    files: Vec<SourceFile>,
    /// Each file's tree: a std file's is shared by every program (`std_tree`,
    /// `std_declarations`).
    trees: Vec<Tree>,
    bases: Vec<PathBuf>,
    deps: Vec<BTreeMap<String, DepRoot>>,
    errors: Vec<SurfaceError>,
    core: bool,
    /// How many files it numbered from `ENTRY` (all but embedded std modules).
    numbered: u32,
    /// How an embedded std file's bodies are read: skipped when the program declares only what
    /// it reaches of std (`lower::Std::Reached`).
    std_bodies: Bodies,
}

/// A loaded file's tree, with how it was read.
struct Tree {
    node: Arc<cst::Node>,
    /// It parsed without errors.
    parsed: bool,
    bodies: Bodies,
    /// The embedded std file it is, its text being the embedded one.
    std: Option<Embedded>,
}

impl Loaded {
    fn add(&mut self, name: String, at: Place, text: &str, sources: &mut SourceMap) {
        let std = Embedded::of(Path::new(&name), text);
        let id = match std.filter(|_| self.core || !self.files.is_empty()) {
            Some(e) => e.file_id(),
            None => {
                self.numbered += 1;
                FileId::User(self.numbered + u32::from(self.core))
            }
        };
        let declared = (std.filter(|_| self.std_bodies == Bodies::Skip)).and_then(std_declarations);
        let tree = match declared {
            Some(d) => Ok((d.tree.clone(), Bodies::Skip)),
            None => match std.and_then(std_tree) {
                Some(node) => Ok((node, Bodies::Parse)),
                None => Err(parse::parse(id, text)),
            },
        };
        let (node, bodies, errs) = match tree {
            Ok((node, bodies)) => (node, bodies, Vec::new()),
            Err((node, errs)) => (Arc::new(node), Bodies::Parse, errs),
        };
        self.trees.push(Tree {
            node,
            parsed: errs.is_empty(),
            bodies,
            std,
        });
        self.bases.push(at.base);
        let deps = at.deps.keys().cloned().collect();
        self.deps.push(at.deps);
        self.errors.extend(errs);
        match self.core {
            true => sources.add_module(id, &name, text),
            false => sources.add_surface(id, &name, text),
        }
        self.files.push(SourceFile {
            id,
            name,
            module: at.module,
            uses: HashMap::new(),
            rooted: Vec::new(),
            deps,
            header: false,
            unsafe_denied: at.unsafe_denied,
        });
    }
}

/// The lossless tree of embedded std file `std`, when it parses without errors, parsed once per
/// process: std's text is constant per binary, and a tree holds byte offsets only, never the
/// file id the program's load order gives the file, so one parse serves every program. A std
/// file with syntax errors has none, as its errors carry its id: the caller parses it itself.
fn std_tree(std: Embedded) -> Option<Arc<cst::Node>> {
    // One cell per file, each filled the first time its file is loaded.
    static TREES: [OnceLock<Option<Arc<cst::Node>>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    let tree = TREES[std.index()].get_or_init(|| {
        let (node, errors) = parse::parse(FileId::OUTSIDE, std.text());
        errors.is_empty().then(|| Arc::new(node))
    });
    tree.clone()
}

/// The syntax tree of embedded std file `std` read whole (`Bodies::Parse`), when it parses
/// without errors, from its tree parsed once per process (`std_tree`): its file id is its place
/// in std (`FileId::EMBEDDED`), and each `use a::b;` naming a module of std reads as importing
/// that module (`Loading::is_module`, which, std naming no dependency, asks whether std has the
/// file).
fn std_file(std: Embedded) -> Option<ast::File> {
    let node = std_tree(std)?;
    let mut file = parse::build_std(std.file_id(), std.text(), &node, Bodies::Parse);
    for u in &mut file.uses {
        if let ast::UseNames::One(one) = &u.names {
            let path = (u.path.iter().map(|p| p.name.as_str()))
                .chain([one.name.name.as_str()])
                .collect::<PathBuf>();
            let at = Path::new(crate::stdlib::ROOT)
                .join(path)
                .with_extension("weir");
            if crate::stdlib::file(&at).is_some() {
                u.path.push(one.name.clone());
                u.names = ast::UseNames::Module(one.alias.clone());
            }
        }
    }
    Some(file)
}

/// The module paths embedded std file `std` read whole loads (`use_keys` of `std_file`), read
/// once per process; `None` when it does not parse.
fn std_uses(std: Embedded) -> Option<&'static [(Vec<String>, Span)]> {
    static USES: [OnceLock<Option<UseKeys>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    let uses = USES[std.index()].get_or_init(|| std_file(std).map(|f| use_keys(&f)));
    uses.as_deref()
}

/// The module paths a file's `use` lines load, each with its line's span.
type UseKeys = Vec<(Vec<String>, Span)>;

/// What `file`'s `use` lines load (`UseKeys`).
fn use_keys(file: &ast::File) -> UseKeys {
    (file.uses.iter())
        .filter(|u| !u.path.is_empty())
        .map(|u| (u.path.iter().map(|p| p.name.clone()).collect(), u.span))
        .collect()
}

/// A std file's word with its offset (`StdItem::words`).
pub(crate) type Word = (u32, &'static str);

/// What a program declaring only what it reaches of std (`ast::Bodies::Skip`, surface.md §11)
/// reads of an embedded std file, made once per process, as `std_tree` is: its tokens, lexed
/// once; the tree of its declarations, each body kept as tokens (`parse::parse_tokens`); and
/// each item's whole tree, parsed from its tokens the first time a program's reach reads the
/// item (`item`).
pub(crate) struct StdDeclarations {
    text: &'static str,
    tokens: Box<[lex::Token]>,
    tree: Arc<cst::Node>,
    /// Each item, in file order: where its declaration starts, and its tokens (those after the
    /// member before it through its last).
    at: Box<[(u32, std::ops::Range<usize>)]>,
    items: Box<[OnceLock<StdItem>]>,
}

/// An item of an embedded std file, parsed whole (`parse::parse_item`): the tree a parse of
/// its file gives it, and its words.
pub(crate) struct StdItem {
    pub node: cst::Node,
    /// Its identifiers, and the key of each token the lowerer turns into a call of std
    /// (`lower::trigger`), each with its offset, in text order: what the declaration passes'
    /// reach reads of it (`lower::items::materialise`).
    pub words: Box<[Word]>,
}

/// The declarations of embedded std file `std` (`StdDeclarations`), when it lexes and parses
/// without errors.
pub(crate) fn std_declarations(std: Embedded) -> Option<&'static StdDeclarations> {
    static DECLARATIONS: [OnceLock<Option<StdDeclarations>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    let read = || {
        let text = std.text();
        let (tokens, errors) = lex::lex(FileId::OUTSIDE, text);
        if !errors.is_empty() {
            return None;
        }
        let (tree, errors) =
            parse::parse_tokens(FileId::OUTSIDE, text, tokens.clone(), errors, Bodies::Skip);
        if !errors.is_empty() {
            return None;
        }
        let mut at = Vec::new();
        let mut prev = 0;
        for n in tree.child_nodes() {
            if n.kind != cst::SyntaxKind::Use {
                let from = tokens.partition_point(|t| t.lo < prev);
                let to = tokens.partition_point(|t| t.lo < n.hi);
                at.push((n.lo, from..to));
            }
            prev = n.hi;
        }
        let items = at.iter().map(|_| OnceLock::new()).collect();
        Some(StdDeclarations {
            text,
            tokens: tokens.into_boxed_slice(),
            tree: Arc::new(tree),
            at: at.into_boxed_slice(),
            items,
        })
    };
    DECLARATIONS[std.index()].get_or_init(read).as_ref()
}

impl StdDeclarations {
    /// The tree of its declarations, each body kept as tokens.
    pub(crate) fn tree(&self) -> &cst::Node {
        &self.tree
    }

    /// The item whose declaration starts at `lo` (`ast::Item::span`), parsed whole once per
    /// process.
    pub(crate) fn item(&self, lo: u32) -> &StdItem {
        let k = (self.at.binary_search_by_key(&lo, |(at, _)| *at)).expect("an item of the file");
        self.items[k].get_or_init(|| {
            let toks = &self.tokens[self.at[k].1.clone()];
            let end = toks.last().map_or(lo, |t| t.hi);
            let mut toks = toks.to_vec();
            toks.push(lex::Token {
                kind: lex::TokenKind::Eof,
                lo: end,
                hi: end,
            });
            let node = parse::parse_item(self.text, toks).expect("a std item parses alone");
            let mut words = Vec::new();
            node.each_token_in(&mut |n, t| match t.kind {
                lex::TokenKind::Ident => words.push((t.lo, t.text(self.text))),
                k => words.extend(lower::trigger(n, k, t.text(self.text)).map(|key| (t.lo, key))),
            });
            StdItem {
                node,
                words: words.into_boxed_slice(),
            }
        })
    }

    /// The item whose declaration starts at `lo`, built whole as file `file`'s
    /// (`parse::build_std_item`): what the declaration passes lower of an item the reach takes.
    pub(crate) fn build(&self, file: FileId, lo: u32) -> ast::Item {
        parse::build_std_item(file, self.text, &self.item(lo).node)
    }
}

/// Where a file sits (§11), as `place` finds it.
struct Place {
    /// Its module path.
    module: Vec<String>,
    /// The directory its `use` paths start from.
    base: PathBuf,
    /// Its package's root, when it is in one.
    root: Option<PathBuf>,
    /// Its package's dependencies, which `use` paths starting with their names load from.
    deps: BTreeMap<String, DepRoot>,
    /// Whether its package's manifest denies its module `unsafe` (S-Unsafe).
    unsafe_denied: Option<UnsafeDenied>,
}

/// Where the file at `path` sits (§11). In a package its module path is the package's name
/// followed by the file's path from the package root, from which its `use` paths start, and its
/// manifest's `unsafe` lines say whether that path under the root may use `unsafe`; outside every
/// package they are `outside` and `entry_dir`, with no gate.
fn place(
    loader: &dyn Loader,
    roots: &mut HashMap<PathBuf, Option<PackageRoot>>,
    path: &Path,
    outside: Vec<String>,
    entry_dir: &Path,
) -> Place {
    let dir = path.parent().unwrap_or(Path::new(""));
    let site = (roots.entry(dir.to_path_buf())).or_insert_with(|| loader.package(dir));
    let stem = path.file_stem().and_then(|s| s.to_str());
    match (site, stem) {
        (Some(site), Some(stem)) => {
            let mut under: Vec<String> = site.sub.clone();
            under.push(stem.to_string());
            let doc_test = loader.doc_test(path);
            let unsafe_denied =
                (doc_test || !site.unsafe_modules.contains(&under)).then(|| UnsafeDenied {
                    package: site.name.clone(),
                    module: under.clone(),
                    doc_test,
                });
            let mut module = vec![site.name.clone()];
            module.extend(under);
            Place {
                module,
                base: site.root.clone(),
                root: Some(site.root.clone()),
                deps: site.deps.clone(),
                unsafe_denied,
            }
        }
        _ => Place {
            module: outside,
            base: entry_dir.to_path_buf(),
            root: None,
            deps: BTreeMap::new(),
            unsafe_denied: None,
        },
    }
}

/// The S-Module message for a package file whose module path is not identifiers.
fn not_a_module_path(file: &Path, module: &[String]) -> Option<String> {
    (!module.iter().all(|s| is_module_segment(s))).then(|| {
        format!(
            "`{}` is at `{}` in package `{}`, which is not a module path: each directory and the file stem must be an identifier without `__`",
            file.display(),
            module[1..].join("/"),
            module[0]
        )
    })
}

/// Whether `a` and `b` name one file: the same path, or the same file on disk.
fn same_file(a: &Path, b: &Path) -> bool {
    a == b
        || (std::fs::canonicalize(a).ok())
            .is_some_and(|a| std::fs::canonicalize(b).is_ok_and(|b| a == b))
}

/// Whether `s` can be a segment of a module path: an identifier without `__`, which Core W
/// names reserve (§11).
pub(crate) fn is_module_segment(s: &str) -> bool {
    ItemPath::parse(s).is_some_and(|p| p.0.len() == 1) && !s.contains("__")
}

/// What a program is elaborated from: a surface entry file's text, or the `use` lines of a
/// Core W file (`syntax::Use`), each loading a module of the embedded std.
#[derive(Clone, Copy)]
enum Root<'a> {
    Entry(&'a str),
    Uses(&'a [crate::syntax::Use]),
}

/// The modules loaded so far and what loading them found.
struct Loading<'l> {
    loader: &'l dyn Loader,
    entry_dir: PathBuf,
    loaded: Loaded,
    errors: Vec<SurfaceError>,
    roots: HashMap<PathBuf, Option<PackageRoot>>,
    /// Each loaded file by module path, a surface entry's included so that `use`ing it loads
    /// it once.
    by_module: HashMap<Vec<String>, usize>,
    missing: HashSet<PathBuf>,
    /// Each loaded file's package root, by load order.
    roots_of: Vec<Option<PathBuf>>,
}

impl Loading<'_> {
    /// The file `use` path `key` names from the loaded file `from` whose `use` paths start at
    /// `base`, and the dependency root it is reached through; `Err` (the S-Module message) for
    /// a path that names a package or an unfetched dependency.
    fn module_file(
        &self,
        key: &[String],
        base: &Path,
        from: Option<usize>,
    ) -> Result<(PathBuf, Option<PathBuf>), String> {
        let std = key.first().is_some_and(|f| f == crate::stdlib::NAME);
        let dep = (key.split_first())
            .filter(|_| !std)
            .and_then(|(first, rest)| {
                let dep = from.and_then(|k| self.loaded.deps[k].get(first))?;
                Some((first, rest, dep.clone()))
            });
        // `std` is a reserved root (decision 825): the embedded std, from any file.
        let (rel, via) = match dep {
            _ if std => {
                let rest = key[1..].iter().collect::<PathBuf>();
                (Path::new(crate::stdlib::ROOT).join(rest), None)
            }
            Some((first, [], _)) => {
                return Err(format!(
                    "`{first}` is a dependency, a package: `use` one of its modules, `{first}::<module>`"
                ));
            }
            Some((first, _, DepRoot::Unfetched)) => {
                return Err(format!(
                    "cannot load module `{}`: dependency `{first}` is not fetched; run `weir fetch`",
                    key.join("::")
                ));
            }
            Some((_, rest, DepRoot::Dir(root))) => {
                (root.join(rest.iter().collect::<PathBuf>()), Some(root))
            }
            None => (base.join(key.iter().collect::<PathBuf>()), None),
        };
        Ok((rel.with_extension("weir"), via))
    }

    /// Whether `use` path `key` names a module file that exists (`use a::b;` then imports
    /// module `a::b`, not item `b` of `a`).
    fn is_module(&self, key: &[String], base: &Path, from: usize) -> bool {
        let Ok((full, _)) = self.module_file(key, base, Some(from)) else {
            return false;
        };
        let loaded = self.loaded.files.iter().any(|f| Path::new(&f.name) == full);
        loaded || (!self.missing.contains(&full) && self.loader.load(&full).is_some())
    }

    /// The file `use` path `key`, written at `span` in the loaded file `from` (none for a Core
    /// W file's `use` lines) whose `use` paths start at `base`, loads: once per module, `None`
    /// (with its S-Module) when it cannot. A path starting with a dependency's name loads from
    /// that dependency's root, and a package file loads only its own package's files and its
    /// dependencies' (decision 4105).
    fn resolve(
        &mut self,
        key: &[String],
        span: Span,
        base: &Path,
        from: Option<usize>,
        sources: &mut SourceMap,
    ) -> Option<FileId> {
        let error = |msg: String| SurfaceError::new(SRule::Module, span, msg);
        let std = key.first().is_some_and(|f| f == crate::stdlib::NAME);
        let (full, via) = match self.module_file(key, base, from) {
            Ok(found) => found,
            Err(msg) => {
                self.errors.push(error(msg));
                return None;
            }
        };
        if self.missing.contains(&full) {
            return None;
        }
        let at = place(
            self.loader,
            &mut self.roots,
            &full,
            key.to_vec(),
            &self.entry_dir,
        );
        let module = at.module.clone();
        if at.root.is_some()
            && let Some(msg) = not_a_module_path(&full, &module)
        {
            self.errors.push(error(msg));
            return None;
        }
        // A package reaches another only through a `dep` line, which its ceiling and `unsafe`
        // acknowledgement ride on.
        let requester = from.and_then(|k| Some((k, self.roots_of[k].clone()?)));
        if let Some((k, own)) = requester
            && !std
        {
            let expected = via.as_deref().unwrap_or(&own);
            if !at.root.as_deref().is_some_and(|r| same_file(r, expected)) {
                let package = &self.loaded.files[k].module[0];
                let msg = match (&via, &at.root) {
                    (Some(_), _) => format!(
                        "`{}` is not a file of dependency `{}`, whose package is rooted at `{}`",
                        full.display(),
                        key[0],
                        expected.display()
                    ),
                    (None, Some(root)) => format!(
                        "`{}` is in package `{}`, which package `{package}` reaches only as a dependency: add `dep {} path {}` to its {}",
                        full.display(),
                        module[0],
                        module[0],
                        root.strip_prefix(&own).unwrap_or(root).display(),
                        MANIFEST
                    ),
                    (None, None) => match self.sibling(&own, &key[0]) {
                        // Decision 4214: a package beside this one (the usual layout), or
                        // beside an ancestor, is reached through a `dep` line too.
                        Some((name, path)) => format!(
                            "`{}` names no file of package `{package}`, and `{}` is no dependency of it; package `{name}` is at `{}`: add `dep {} path {}` to `{package}`'s {}",
                            key.join("::"),
                            key[0],
                            path.display(),
                            key[0],
                            path.display(),
                            MANIFEST
                        ),
                        None => format!(
                            "cannot load module `{}`: `{}` is no file of package `{package}`, and `{}` is no dependency of it (a `dep {} path <dir>` line in its {} names one)",
                            key.join("::"),
                            full.display(),
                            key[0],
                            key[0],
                            MANIFEST
                        ),
                    },
                };
                self.errors.push(error(msg));
                return None;
            }
        }
        let target = match self.by_module.get(&module) {
            Some(&k) if same_file(Path::new(&self.loaded.files[k].name), &full) => k,
            Some(&k) => {
                let msg = format!(
                    "`{}` and `{}` are both module `{}`",
                    self.loaded.files[k].name,
                    full.display(),
                    module.join("::")
                );
                self.errors.push(error(msg));
                return None;
            }
            None => match self.loader.load(&full) {
                Some(src) => {
                    let k = self.loaded.files.len();
                    self.by_module.insert(module, k);
                    let name = full.to_string_lossy().into_owned();
                    self.roots_of.push(at.root.clone());
                    self.loaded.add(name, at, &src, sources);
                    k
                }
                None => {
                    let msg = format!(
                        "cannot load module `{}` ({})",
                        key.join("::"),
                        full.display()
                    );
                    self.errors.push(error(msg));
                    self.missing.insert(full);
                    return None;
                }
            },
        };
        Some(self.loaded.files[target].id)
    }

    /// Loads the module path `segs`, written at `span` in loaded file `k` from its root (`std`
    /// or a dependency's name), reaches (§11 "Rooted paths"), as a `use` of it would: its
    /// longest leading segments, the last one never and the root alone never, that name a
    /// module file. A path into an unfetched dependency, which has no file to look in, is the
    /// S-Module of its first module's `use`.
    fn rooted(&mut self, k: usize, segs: &[String], span: Span, sources: &mut SourceMap) {
        let base = self.loaded.bases[k].clone();
        let mut keys = (2..segs.len()).rev().map(|n| &segs[..n]);
        let key = match self.loaded.deps[k].get(&segs[0]) {
            Some(DepRoot::Unfetched) => keys.next_back(),
            _ => keys.find(|key| self.is_module(key, &base, k)),
        };
        let Some(key) = key.map(<[String]>::to_vec) else {
            return;
        };
        if let Some(target) = self.resolve(&key, span, &base, Some(k), sources) {
            let file = &mut self.loaded.files[k];
            file.rooted.push((segs[0].clone(), span));
            file.uses.insert(key, target);
        }
    }

    /// A package named by directory `name` beside package root `own` or beside one of its
    /// three nearest ancestors, which a `use` of `name::…` meant to reach (decision 4214): its
    /// package name and its root as a `dep` line of `own` writes it (`../ring`).
    fn sibling(&self, own: &Path, name: &str) -> Option<(String, PathBuf)> {
        let mut up = PathBuf::new();
        for _ in 0..3 {
            up.push("..");
            let candidate = own.join(&up).join(name);
            let found = self.loader.package(&candidate).filter(|p| p.sub.is_empty());
            if let Some(p) = found.filter(|_| !same_file(&candidate, own)) {
                return Some((p.name, up.join(name)));
            }
        }
        None
    }
}

/// How messages name what lowering generated in an item (§12): each local and generated call
/// argument by the construct it stands for, quoting that construct's text when it is short.
fn generated_names(sources: &SourceMap, made: &[lower::Made]) -> Vec<Generated> {
    let text = |at: Span| {
        (sources
            .slice(at)
            .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" ")))
        .filter(|s| !s.is_empty() && s.chars().count() <= 40)
    };
    let line = |at: Span| sources.loc(at).line;
    let mut out = Vec::new();
    for m in made {
        match m {
            lower::Made::ForIter { name, iter, call } => {
                let alone = format!("the iterator of the `for` loop at line {}", line(*call));
                out.push(Generated::Arg {
                    at: *call,
                    arg: 1,
                    what: alone.clone(),
                });
                let inline = text(*iter).unwrap_or_else(|| "_".to_string());
                out.push(Generated::Local {
                    name: name.clone(),
                    alone,
                    inline,
                });
            }
            lower::Made::Temp { name, of } => {
                let alone = match text(*of) {
                    Some(t) => format!("the temporary holding `{t}`"),
                    None => format!("the temporary at line {}", line(*of)),
                };
                let inline = text(*of).unwrap_or_else(|| "_".to_string());
                out.push(Generated::Local {
                    name: name.clone(),
                    alone,
                    inline,
                });
            }
            lower::Made::Format { name, literal } => {
                let alone = format!("the string the `f\"…\"` at line {} builds", line(*literal));
                let inline = "_".to_string();
                out.push(Generated::Local {
                    name: name.clone(),
                    alone: alone.clone(),
                    inline,
                });
                let at = Span {
                    hi: literal.lo,
                    ..*literal
                };
                out.push(Generated::Arg {
                    at,
                    arg: 1,
                    what: alone,
                });
                out.push(Generated::Arg {
                    at,
                    arg: 2,
                    what: format!("the text of the `f\"…\"` at line {}", line(*literal)),
                });
            }
            lower::Made::TryExit { at, none } => out.push(Generated::TryExit {
                at: *at,
                returns: if *none { "`None`" } else { "its `Err`" }.to_string(),
            }),
            lower::Made::Hole {
                hole,
                literal,
                first,
            } => {
                let (text_arg, hole_arg, side) = match first {
                    true => (2, 1, "after"),
                    false => (1, 2, "before"),
                };
                out.push(Generated::Arg {
                    at: *hole,
                    arg: text_arg,
                    what: format!(
                        "the text {side} it in the `f\"…\"` at line {}",
                        line(*literal)
                    ),
                });
                let what = match text(*hole) {
                    Some(t) => format!("the interpolated value `{t}`"),
                    None => "the interpolated value".to_string(),
                };
                out.push(Generated::Arg {
                    at: *hole,
                    arg: hole_arg,
                    what,
                });
            }
            lower::Made::View { call, hole } => {
                let what = match text(*hole) {
                    Some(t) => format!("the interpolated value `{t}`"),
                    None => "the interpolated value".to_string(),
                };
                out.push(Generated::Arg {
                    at: *call,
                    arg: 1,
                    what,
                });
            }
            lower::Made::Method { call } => out.push(Generated::Method { at: *call }),
            lower::Made::Callee { call, callee } => out.push(Generated::Callee {
                at: *call,
                callee: text(*callee).map_or("the callee".to_string(), |t| format!("`{t}`")),
            }),
            lower::Made::Wrapping { block } => out.push(Generated::Wrapping { at: *block }),
        }
    }
    out
}

/// A method's receiver, `__self` in Core W (where `self` is no name), as messages name it.
fn receiver() -> (String, String) {
    ("__self".to_string(), "self".to_string())
}

type Lowered = Result<(Program, Vec<Committed>), Vec<SurfaceError>>;

/// What of a rejected surface program the check still judges (surface.md §1 "Errors of every
/// phase"), with the names its messages show and what it removed of the program as written.
pub struct Rest {
    pub program: Program,
    pub names: Names,
    /// Every declaration the poison removed, for an error of its own or by a cascade (a
    /// `const` reaching an absent body, a declaration reading a removed one): what is left may
    /// resolve a name to another item than the program as written does.
    pub removed: Vec<Removed>,
}

/// A declaration `Rest` left out whole (an absent function's body is not one).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Removed {
    /// A `#[test]` function, by its path as `weir test` prints it (`demo::util::parses`) and
    /// its file-absolute span.
    Test { path: String, at: Span },
    /// Any other item, or an inherent method, at its file-absolute span.
    Declaration { at: Span },
}

/// A rejected surface program: its `S-` errors, and what of it is still checked, when an error
/// leaves any.
pub struct Rejected {
    pub errors: Vec<SurfaceError>,
    pub rest: Option<Rest>,
}

/// The program elaborated from a `Root`, with the committed `.iface` of each loaded file, std's
/// modules lowered as `lowering` says; when it is rejected, what of a surface program is still
/// checked (`rest`). `Err`, holding std's base being built, when `cancel` becomes true while it
/// waits for that build.
fn elaborate_files(
    entry_path: &str,
    root: Root<'_>,
    loader: &dyn Loader,
    sources: &mut SourceMap,
    prelude: Program,
    opts: LoadOptions,
    (lowering, cancel): (StdLowering, Option<&AtomicBool>),
) -> Result<(Elaboration, Lowered, Option<Rest>), lower::KeptBase> {
    let entry_dir = Path::new(entry_path).parent().unwrap_or(Path::new(""));
    let core = matches!(root, Root::Uses(_));
    let mut ld = Loading {
        loader,
        entry_dir: entry_dir.to_path_buf(),
        loaded: Loaded {
            core,
            ..Loaded::default()
        },
        errors: Vec::new(),
        roots: HashMap::new(),
        by_module: HashMap::new(),
        missing: HashSet::new(),
        roots_of: Vec::new(),
    };
    let mut in_std: Option<bool>;
    match root {
        Root::Entry(entry_src) => {
            let stem = Path::new(entry_path).file_stem().and_then(|s| s.to_str());
            let outside = stem.map(|s| vec![s.to_string()]).unwrap_or_default();
            let mut entry = place(
                loader,
                &mut ld.roots,
                Path::new(entry_path),
                outside,
                entry_dir,
            );
            // An entry in a package is named as a module of it, so its `.iface` is the same
            // when `use`d.
            ld.roots_of.push(entry.root.clone());
            let entry_module = entry.module.clone();
            if entry.root.is_some() {
                if let Some(msg) = not_a_module_path(Path::new(entry_path), &entry_module) {
                    let at = Span {
                        file: FileId::ENTRY,
                        item: ItemId::FILE,
                        lo: 0,
                        hi: 0,
                    };
                    ld.errors.push(SurfaceError::new(SRule::Module, at, msg));
                }
            } else {
                entry.module = Vec::new();
            }
            // A module of std itself (checked on its own, `weir interface --lib std/m.weir`)
            // reaches std's modules by package-relative paths, as its `use` lines do.
            in_std = Some(entry_module.first().map(String::as_str) == Some(crate::stdlib::NAME));
            ld.by_module.insert(entry_module, 0);
            (ld.loaded).add(entry_path.to_string(), entry, entry_src, sources);
        }
        Root::Uses(uses) => {
            for u in uses {
                ld.resolve(&u.path, u.span, entry_dir, None, sources);
            }
            // A std module names every std module its bodies need in its own `use` lines, so a
            // Core W file reaching only std loads what those lines reach (decision 6791); one
            // reaching a surface module of a package loads what a surface entry loads.
            in_std = (!ld.loaded.files.is_empty()).then_some(false);
        }
    }
    // A surface program outside std loads what it names of std (decision 8700); std's own
    // modules, as the entry, and a Core W file's `use` lines see all of it.
    let lazy = opts.std != StdLoad::Whole && !core && in_std == Some(false);
    let outside_std = !core && in_std == Some(false);
    // A program outside std loading all of it is lowered over std's lowering, which the process
    // keeps (`lower::StdBase`), building none of std's files unless it builds that lowering.
    let over_kept = opts.std == StdLoad::Whole && outside_std && lowering == StdLowering::Kept;
    // Declaring only what it reaches of std (`lower::Std::Reached`), a program builds an
    // embedded std file's items with their declarations alone, and the reach builds whole
    // those it takes.
    if lazy && opts.std == StdLoad::Reached {
        ld.loaded.std_bodies = Bodies::Skip;
    }
    let mut pending: Vec<Pending> = Vec::new();
    // The identifiers the files outside std write, read once they are all loaded (std loads
    // none of them), for the lazy lines' names.
    let mut written: Option<lazy::Written> = None;

    let mut ast_files = Vec::new();
    // The embedded std modules read whole over std's kept lowering, built only when that
    // lowering is (`std_base`) or there is none.
    let mut std_whole: Vec<Embedded> = Vec::new();
    let mut implicit = Vec::new();
    // Files first loaded by the implicit modules (and what they `use`) are implicit too.
    let mut first_implicit = usize::MAX;
    let mut idx = 0;
    loop {
        // The prelude types' methods, once every module the program names is loaded (so its
        // files keep their ids): loaded as if the entry `use`d their modules, each only when
        // a file outside std names one of its type's methods or consts, unless `lazy` is off.
        if idx == ld.loaded.files.len()
            && let Some(in_std) = in_std.take()
            && !(core
                && (ld.loaded.files.iter()).all(|f| crate::stdlib::is_std(Path::new(&f.name))))
        {
            let at = Span {
                file: FileId::ENTRY,
                item: ItemId::FILE,
                lo: 0,
                hi: 0,
            };
            let base = ld.loaded.bases[0].clone();
            first_implicit = ld.loaded.files.len();
            // `std::string`, whose functions an interpolated literal calls (surface.md §5), is
            // loaded as an implicit module when a file outside std writes one (decision 9276),
            // and `std::debug` when one writes a hole `{x:?}` (decision 10600); `std::bytes`
            // when one names a method of a byte view.
            let debug = shows_debug(&ld, sources);
            let named = match lazy {
                true => {
                    let mut named = prelude_named(&ld, sources, &mut written);
                    named.extend(IMPLICIT_STD_MODULES.iter().map(|_| true));
                    named.push(interpolates(&ld));
                    named.push(names_byte_method(written.as_ref()));
                    named.extend(debug.then_some(true));
                    named
                }
                false => Vec::new(),
            };
            let modules = (PRELUDE_TYPE_MODULES.iter().map(|(_, m)| *m))
                .chain(IMPLICIT_STD_MODULES.iter().copied())
                .chain(std::iter::once(INTERP_MODULE))
                .chain(std::iter::once(BYTES_MODULE))
                .chain(debug.then_some(DEBUG_MODULE))
                .chain((opts.std == StdLoad::Whole).then_some(PRELUDE_MODULE));
            for (i, module) in modules.enumerate() {
                let key = &module[usize::from(in_std)..];
                let key: Vec<String> = key.iter().map(|s| s.to_string()).collect();
                if named.get(i) == Some(&false) && !ld.by_module.contains_key(&key) {
                    continue;
                }
                match ld.resolve(&key, at, &base, Some(0), sources) {
                    Some(f) if f != FileId::ENTRY => implicit.push(f),
                    _ => {}
                }
            }
        }
        if idx == ld.loaded.files.len() {
            if follow_lazy(&mut ld, &mut pending, &ast_files, sources, written.as_ref()) {
                continue;
            }
            break;
        }
        let id = ld.loaded.files[idx].id;
        let tree = &ld.loaded.trees[idx];
        let node = &tree.node;
        let text = sources.text(id).expect("registered");
        let base = ld.loaded.bases[idx].clone();
        let mut rooted = Vec::new();
        // An embedded std module read whole over std's kept lowering is built only when that
        // lowering is: its `use` lines are read once per process (`std_uses`).
        let kept = match (tree.std, tree.bodies, id.embedded()) {
            (Some(e), Bodies::Parse, Some(_)) if over_kept => std_uses(e).map(|us| (e, us)),
            _ => None,
        };
        // A file with syntax errors or a reserved identifier is not built (or followed): the
        // program stops after parsing anyway. The embedded std holds no reserved identifier.
        let built = match kept {
            Some(_) => None,
            None => tree.parsed.then(|| {
                match crate::stdlib::is_std(Path::new(&ld.loaded.files[idx].name)) {
                    true => Ok(parse::build_std(id, text, node, tree.bodies)),
                    false => parse::build(id, text, node),
                }
            }),
        };
        let uses: Vec<(Vec<String>, Span)> = match (kept, built) {
            (Some((e, us)), _) => {
                std_whole.push(e);
                us.to_vec()
            }
            (None, Some(Ok(mut ast_file))) => {
                let deps = &ld.loaded.deps[idx];
                let is_root = |s: &str| s == crate::stdlib::NAME || deps.contains_key(s);
                // No embedded std file writes the identifier `std`
                // (`tests::std_files_root_no_path`), so none roots a path.
                rooted = match tree.std {
                    Some(_) => Vec::new(),
                    None => rooted_paths(node, text, id, is_root),
                };
                // `use a::b;` imports module `a::b` when its file exists, else item `b` of `a`;
                // so does `use a::b as c;`, binding `c`.
                for u in &mut ast_file.uses {
                    if let ast::UseNames::One(one) = &u.names {
                        let mut key: Vec<String> = u.path.iter().map(|p| p.name.clone()).collect();
                        key.push(one.name.name.clone());
                        if ld.is_module(&key, &base, idx) {
                            u.path.push(one.name.clone());
                            u.names = ast::UseNames::Module(one.alias.clone());
                        }
                    }
                }
                let us = use_keys(&ast_file);
                ast_files.push(ast_file);
                us
            }
            (None, Some(Err(errs))) => {
                ld.loaded.errors.extend(errs);
                Vec::new()
            }
            (None, None) => Vec::new(),
        };
        for (key, span) in uses {
            // A line of `LAZY_STD_USES` waits until every other file is loaded.
            if lazy && lazy::lazy_use(&ld.loaded.files[idx].module, &key).is_some() {
                pending.push(Pending {
                    file: idx,
                    key,
                    span,
                    line: None,
                });
                continue;
            }
            if let Some(target) = ld.resolve(&key, span, &base, Some(idx), sources) {
                ld.loaded.files[idx].uses.insert(key, target);
            }
        }
        // A path from `std` or a dependency's name loads what it reaches, as a `use` would.
        for (segs, span) in rooted {
            ld.rooted(idx, &segs, span, sources);
        }
        idx += 1;
    }
    // A lazy line not followed, read when it was not (`follow_lazy`): its file is what it is to
    // a program that names none of the items reaching it and calls none of the impls it gates.
    for p in pending {
        let id = ld.loaded.files[p.file].id;
        let line = p.line.expect("read when it was not followed");
        let file = ast_files
            .iter_mut()
            .find(|a| a.file == id)
            .expect("std builds");
        lazy::drop_items(file, &p.key, &line.reach.items, line.traits);
    }
    let later: Vec<FileId> = (ld.loaded.files.iter().skip(first_implicit))
        .map(|f| f.id)
        .filter(|f| *f != FileId::ENTRY && !implicit.contains(f))
        .collect();
    implicit.extend(later);
    let Loading {
        loaded:
            Loaded {
                mut files,
                errors: parse_errors,
                ..
            },
        errors: mod_errors,
        roots_of,
        ..
    } = ld;
    // A Core W entry is no loaded file: its package is its directory's (decision 2441).
    let core_entry = core.then(|| loader.package(entry_dir)).flatten();
    let entry_root = match core {
        true => core_entry.as_ref().map(|p| p.root.clone()),
        false => roots_of.first().cloned().flatten(),
    };
    let packages = package_of(&files, &roots_of, core_entry);
    let committed = committed_interfaces(
        &mut files,
        &roots_of,
        entry_root.as_deref(),
        loader,
        opts.headers,
    );

    let fail =
        |files, nav, warnings, errors, partial, base| -> (Elaboration, Lowered, Option<Rest>) {
            let elab = Elaboration {
                files,
                names: None,
                nav,
                warnings,
                partial,
                values: Values::default(),
                base,
            };
            (elab, Err(errors), None)
        };
    if !parse_errors.is_empty() {
        let none = PartialTypes::default();
        return Ok(fail(
            files,
            Arc::default(),
            Vec::new(),
            parse_errors,
            none,
            None,
        ));
    }
    if !mod_errors.is_empty() {
        let none = PartialTypes::default();
        return Ok(fail(
            files,
            Arc::default(),
            Vec::new(),
            mod_errors,
            none,
            None,
        ));
    }

    let opaque = lower::Opaque::new(&committed);
    std_whole.sort_unstable_by_key(|e| e.index());
    // Every std file comes through `package::Std` as the embedded text, so std's set is the key.
    let kept = match over_kept {
        true => Some(std_base(&std_whole, opts.headers, cancel)?),
        false => None,
    };
    let base = kept.as_ref().and_then(lower::KeptBase::base);
    // A program not lowered over std's kept lowering lowers std's trees with its own: std's
    // embedded modules first, in std's order, then the program's files as loaded, so std's
    // items are numbered before the program's (`Decls::collect`) and an edit of the program
    // moves none of them.
    if base.is_none() {
        ast_files.extend(std_whole.iter().filter_map(|&e| std_file(e)));
    }
    ast_files.sort_by_key(|f| f.file.embedded().map_or((1, 0), |k| (0, k)));
    let std_first = match (base, opts.std, lowering) {
        (Some(base), _, _) => StdFirst::Over(base),
        (None, StdLoad::Whole, StdLowering::First) if outside_std => StdFirst::After,
        (None, _, _) => StdFirst::Together,
    };
    let ready = Ready {
        core,
        implicit: &implicit,
        files: &files,
        packages: &packages,
        std: match (opts.std, written.as_ref()) {
            (StdLoad::Reached, Some(w)) if lazy => lower::Std::Reached(w),
            (StdLoad::Reached | StdLoad::Named | StdLoad::Whole, _) => lower::Std::Whole,
        },
        std_first,
    };
    // What code the warnings judge (design decision 91): the entry's package's own surface
    // files, never std's, a header's, a dependency's or a Core W entry's.
    let entry = packages.whose(FileId::ENTRY);
    let judged: Vec<FileId> = (files.iter())
        .filter(|f| {
            !core
                && !f.header
                && !crate::stdlib::is_std(Path::new(&f.name))
                && packages.whose(f.id) == entry
        })
        .map(|f| f.id)
        .collect();
    let none = lower::LeftOut::default();
    let (nav, names, warnings, lowered) =
        ready.lower(sources, &ast_files, &prelude, &opaque, &none, &judged);
    let nav = Arc::new(nav);
    // Every message, a surface error's too, names items as the author writes them: a Core W
    // file's author writes Core W names.
    if !core {
        sources.set_names(names.renamed().chain([receiver()]), names.imports().clone());
    }
    let (mut errors, partial) = match lowered.map(|l| ready.program(l, &names, sources)) {
        Ok(Ok((program, values))) => {
            let elab = Elaboration {
                files,
                names: Some(names),
                nav,
                warnings,
                partial: PartialTypes::default(),
                values,
                base: kept,
            };
            return Ok((elab, Ok((program, committed)), None));
        }
        Ok(Err(drop_errors)) => (drop_errors, PartialTypes::default()),
        Err(failed) => {
            let partial = match opts.partial {
                Partial::Dropped => PartialTypes::default(),
                Partial::Kept => {
                    let own: Vec<FileId> = (files.iter())
                        .filter(|f| !crate::stdlib::is_std(Path::new(&f.name)))
                        .map(|f| f.id)
                        .collect();
                    PartialTypes::of(&failed, |f| own.contains(&f), |i| names.relocated(i))
                }
            };
            (failed.errors, partial)
        }
    };
    // A Core W file's `use` lines report the errors alone: it is not a surface program.
    let rest = match core {
        true => None,
        false => rest(
            &ready,
            &ast_files,
            &prelude,
            &opaque,
            &names,
            sources,
            &mut errors,
        ),
    };
    let rest = rest.map(|(mut program, names, removed)| {
        let lib = program.interfaces.lib;
        program.interfaces = declare(&program, sources, &committed);
        program.interfaces.lib = opts.library || lib;
        Rest {
            program,
            names,
            removed,
        }
    });
    let (elab, errors, _) = fail(files, nav, warnings, errors, partial, kept);
    Ok((elab, errors, rest))
}

/// Std's lowering for a program outside std loading all of it (`lower::StdBase`), `std` the
/// embedded std modules it loads, in std's order, read as headers when `headers`: the one an
/// analysis of this process holds for the same modules, else the one lowering them alone
/// builds; `Err`, holding it, once `cancel` is set while it waits for that build.
fn std_base(
    std: &[Embedded],
    headers: bool,
    cancel: Option<&AtomicBool>,
) -> Result<lower::KeptBase, lower::KeptBase> {
    let key = lower::StdKey {
        modules: std.iter().map(|e| e.index() as u32).collect(),
        headers,
    };
    let build = || {
        let mut sources = SourceMap::default();
        let prelude = parsed_prelude(&mut sources);
        let (files, committed) = std_files(std, headers, &mut sources);
        let trees: Vec<ast::File> = std.iter().filter_map(|&e| std_file(e)).collect();
        let opaque = lower::Opaque::new(&committed);
        lower::StdBase::build(&files, &sources, &trees, prelude, &opaque)
    };
    lower::StdBase::cached(key, build, cancel)
}

/// What a program loading the embedded std modules `std` describes them as, read as headers
/// when `headers`, and their committed `.iface` files, their texts added to `sources`: std's
/// alone decide them, so no program is an input of std's base.
fn std_files(
    std: &[Embedded],
    headers: bool,
    sources: &mut SourceMap,
) -> (Vec<SourceFile>, Vec<Committed>) {
    let loader = crate::package::Std(&NoFiles);
    let mut roots = HashMap::new();
    let module_of = |key: &[String]| {
        let at = Path::new(crate::stdlib::ROOT).join(key.iter().collect::<PathBuf>());
        Embedded::at(&at.with_extension("weir"))
    };
    let mut files: Vec<SourceFile> = (std.iter())
        .map(|&e| {
            let name = Path::new(crate::stdlib::ROOT).join(FILES[e.index()].0);
            let at = place(&loader, &mut roots, &name, Vec::new(), Path::new(""));
            let uses = (std_uses(e).unwrap_or_default().iter())
                .filter_map(|(key, _)| Some((key.clone(), module_of(key)?.file_id())))
                .collect();
            let name = name.to_string_lossy().into_owned();
            sources.add_surface(e.file_id(), &name, e.text());
            SourceFile {
                id: e.file_id(),
                name,
                module: at.module,
                uses,
                rooted: Vec::new(),
                deps: at.deps.into_keys().collect(),
                header: false,
                unsafe_denied: at.unsafe_denied,
            }
        })
        .collect();
    let root = Some(PathBuf::from(crate::stdlib::ROOT));
    let roots = vec![root; files.len()];
    let committed = committed_interfaces(&mut files, &roots, None, &loader, headers);
    (files, committed)
}

/// How a program's own files are lowered beside std's (`Ready::lower`).
#[derive(Clone, Copy)]
enum StdFirst<'a> {
    /// With std's, in one set.
    Together,
    /// Over std's lowering, which the process keeps.
    Over(&'a lower::StdBase),
    /// After std's, lowered first as a set of their own in one environment: what a lowering
    /// over the kept base equals (`StdLowering::First`).
    After,
}

/// What a lowered program needs before it is checked, the same for the program and for what of
/// a rejected one is still checked (`rest`).
struct Ready<'a> {
    core: bool,
    implicit: &'a [FileId],
    files: &'a [SourceFile],
    /// What of std is lowered: what the program reaches when it loads std lazily.
    std: lower::Std<'a>,
    packages: &'a PackageOf,
    /// How its own files are lowered beside std's.
    std_first: StdFirst<'a>,
}

impl Ready<'_> {
    /// The program's files, `ast_files` (std's embedded modules first), lowered over `prelude`
    /// without what `left_out` says: its own over std's lowering when there is one.
    fn lower(
        &self,
        sources: &SourceMap,
        ast_files: &[ast::File],
        prelude: &Program,
        opaque: &lower::Opaque,
        left_out: &lower::LeftOut,
        judged: &[FileId],
    ) -> (
        nav::Nav,
        Names,
        Vec<SurfaceError>,
        Result<lower::Lowered, lower::Failed>,
    ) {
        let own = ast_files.partition_point(|f| f.file.embedded().is_some());
        let (files, std) = (self.files, self.std);
        match self.std_first {
            StdFirst::Over(base) => {
                base.lower(files, sources, &ast_files[own..], opaque, left_out, judged)
            }
            StdFirst::After => {
                let none = lower::LeftOut::default();
                let lowering = lower::Lowering::new(prelude.clone()).exporting();
                let std_files = &ast_files[..own];
                let lowering =
                    lowering.lower_files(files, sources, std_files, opaque, &none, std, &[]);
                let lowering = lowering.elaborate_drops().expect("std's modules elaborate");
                let own_files = &ast_files[own..];
                let lowering =
                    lowering.lower_files(files, sources, own_files, opaque, left_out, std, judged);
                lowering.finish(sources)
            }
            StdFirst::Together => lower::lower(
                files,
                sources,
                ast_files,
                prelude.clone(),
                opaque,
                left_out,
                std,
                judged,
            ),
        }
    }

    /// `lowered` with its implicit drops and the names its messages show; `Err`, the drop
    /// elaboration's errors.
    fn program(
        &self,
        lowered: lower::Lowered,
        names: &Names,
        sources: &mut SourceMap,
    ) -> Result<(Program, Values), Vec<SurfaceError>> {
        let lower::Lowered {
            mut program,
            mut types,
            origins,
            try_exits,
            elaborated,
        } = lowered;
        for (item, at) in origins {
            sources.set_anchor(item, at.lo);
        }
        // Drop elaboration works on the lowered program, whose spans count from each item's
        // anchor; a surface diagnostic is file-absolute.
        let mut drop_errors = drops::elaborate(&mut program, &mut types, &try_exits, elaborated);
        if !drop_errors.is_empty() {
            for e in &mut drop_errors {
                e.span = nav::file_span(sources, e.span);
            }
            return Err(drop_errors);
        }
        names.annotate(sources);
        program.implicit_files = self.implicit.to_vec();
        program.packages = std::mem::take(&mut program.packages).placed(self.packages);
        program.std_files = (self.files.iter())
            .filter(|f| {
                (self.core || f.id != FileId::ENTRY) && crate::stdlib::is_std(Path::new(&f.name))
            })
            .map(|f| f.id)
            .collect();
        crate::syntax::derive_const_tables(&mut program);
        crate::syntax::fill_homes(&mut program);
        Ok((program, types.into_values()))
    }
}

/// The package of each loaded file (`Program::packages`): std's by its path, another's by the
/// root it was loaded from (`roots_of`, by load order), named by its module path's first
/// segment; a Core W entry is its directory's (decision 2441).
fn package_of(
    files: &[SourceFile],
    roots_of: &[Option<PathBuf>],
    core_entry: Option<PackageRoot>,
) -> PackageOf {
    let loaded = files.iter().zip(roots_of).filter_map(|(f, root)| {
        if crate::stdlib::is_std(Path::new(&f.name)) {
            return Some((f.id, None, crate::stdlib::NAME.to_string()));
        }
        Some((f.id, Some(root.clone()?), f.module.first()?.clone()))
    });
    let entry = core_entry.map(|p| (FileId::USER, Some(p.root), p.name));
    PackageOf::new(loaded.chain(entry))
}

/// What of a rejected program the check still judges, with the names its messages show
/// (surface.md §1 "Errors of every phase"): the program lowered again without what `errors`
/// poison, and without what each lowering's own errors poison until one lowers clean. Those
/// errors are not reported: each exists only because an item was left out. The errors drop
/// elaboration finds in what is left are, and join `errors`. `None` when an error lies in no
/// item.
fn rest(
    ready: &Ready<'_>,
    ast_files: &[ast::File],
    prelude: &Program,
    opaque: &lower::Opaque,
    first: &Names,
    sources: &mut SourceMap,
    errors: &mut Vec<SurfaceError>,
) -> Option<(Program, Names, Vec<Removed>)> {
    let mut poison = poison::Poison::default();
    if !poison.add(ast_files, errors.iter()) {
        return None;
    }
    loop {
        let (files, left_out) = poison.apply(ast_files);
        // Its warnings are the first lowering's, of more of the program.
        let (_, names, _, lowered) = ready.lower(sources, &files, prelude, opaque, left_out, &[]);
        // The names of the items left out too, which `errors` may name.
        let renamed = first.renamed().chain(names.renamed()).chain([receiver()]);
        sources.set_names(renamed, names.imports().clone());
        let lowered = match lowered {
            Ok(lowered) => lowered,
            Err(failed) => match poison.add(ast_files, &failed.errors) {
                true => continue,
                false => return None,
            },
        };
        let mut program = match ready.program(lowered, &names, sources) {
            Ok((program, _)) => program,
            Err(drop_errors) => {
                if !poison.add(ast_files, &drop_errors) {
                    return None;
                }
                errors.extend(drop_errors);
                continue;
            }
        };
        // A `const`'s value is computed from the bodies its initialiser reaches: one reaching
        // a body left absent is poisoned too.
        let graph = crate::check::ConstGraph::new(&program);
        let absent: HashSet<ItemId> = (program.fns.iter())
            .filter(|f| program.absent.contains(&f.name))
            .map(|f| f.span.item)
            .collect();
        let reaching: Vec<Span> = (program.consts.iter())
            .filter(|_| !absent.is_empty())
            .filter(|c| graph.reach(c.span.item).iter().any(|i| absent.contains(i)))
            .map(|c| nav::file_span(sources, c.span))
            .collect();
        if !reaching.is_empty() {
            match poison.add_at(ast_files, reaching.into_iter().map(|s| (s, true))) {
                true => continue,
                false => return None,
            }
        }
        if poison.removed_main(ast_files) {
            program.interfaces.lib = true;
        }
        let module = |file: FileId| {
            (ready.files.iter())
                .find(|f| f.id == file)
                .map_or(&[][..], |f| &f.module[..])
        };
        return Some((program, names, poison.removals(ast_files, module)));
    }
}

/// Each path the file of tree `tree` (text `src`, id `file`) writes outside its `use` lines
/// whose first segment `is_root` holds of (§11 "Rooted paths"): its segments, to the first
/// `::` no identifier follows (`::<`, `::{`), and its span. A path is read whole, so a segment
/// after a `::` starts none.
fn rooted_paths(
    tree: &cst::Node,
    src: &str,
    file: FileId,
    is_root: impl Fn(&str) -> bool,
) -> Vec<(Vec<String>, Span)> {
    let sep = |t: &lex::Token| t.kind == lex::TokenKind::Sym(lex::Sym::ColonColon);
    let ident = |t: &lex::Token| t.kind == lex::TokenKind::Ident;
    let mut out = Vec::new();
    for item in (tree.child_nodes()).filter(|n| n.kind != cst::SyntaxKind::Use) {
        let mut toks: Vec<&lex::Token> = Vec::new();
        item.each_token(&mut |t| {
            if !t.is_trivia() {
                toks.push(t);
            }
        });
        let mut i = 0;
        while i < toks.len() {
            let mut j = i;
            while let [s, n, ..] = &toks[j + 1..]
                && sep(s)
                && ident(n)
            {
                j += 2;
            }
            if ident(toks[i]) && is_root(toks[i].text(src)) {
                let segs = (toks[i..=j].iter().step_by(2))
                    .map(|t| t.text(src).to_string())
                    .collect();
                let span = Span {
                    file,
                    item: ItemId::FILE,
                    lo: toks[i].lo,
                    hi: toks[j].hi,
                };
                out.push((segs, span));
            }
            i = j + 1;
        }
    }
    out
}

/// Whether a file outside std names a method or const of each prelude type, by
/// `PRELUDE_TYPE_MODULES`' order: its module is loaded only then (decision 8700). The names
/// are its committed `.iface`'s, which every module of it has (tests/std.rs reads them too); a
/// method by its name, a const by its path (`f64::PI`, decision 10490). Reads what the files
/// outside std write into `written`, which the lazy lines' names read too.
fn prelude_named(
    ld: &Loading<'_>,
    sources: &SourceMap,
    written: &mut Option<lazy::Written>,
) -> Vec<bool> {
    // Each module's `.iface` read once, though `std::num` and `std::math` hold several types'.
    let mut names: Vec<Vec<(&'static str, bool)>> = vec![Vec::new(); PRELUDE_TYPE_MODULES.len()];
    for (k, (_, module)) in PRELUDE_TYPE_MODULES.iter().enumerate() {
        if PRELUDE_TYPE_MODULES[..k].iter().any(|(_, m)| m == module) {
            continue;
        }
        let iface =
            (module.iter().skip(1)).fold(PathBuf::from(crate::stdlib::ROOT), |p, m| p.join(m));
        let text = crate::stdlib::file(&iface.with_extension("iface")).expect("its .iface");
        for (ty, name, konst) in lazy::prelude_names(text) {
            let of = (PRELUDE_TYPE_MODULES[k..].iter())
                .position(|(t, m)| *t == ty && m == module)
                .map(|i| k + i);
            if let Some(i) = of {
                names[i].push((name, konst));
            }
        }
    }
    let consts: Vec<(&'static str, &'static str)> = (PRELUDE_TYPE_MODULES.iter().zip(&names))
        .flat_map(|((ty, _), ns)| ns.iter().filter(|(_, k)| *k).map(move |(n, _)| (*ty, *n)))
        .collect();
    let written = written.insert(lazy::Written::default());
    for (f, tree) in ld.loaded.files.iter().zip(&ld.loaded.trees) {
        if !crate::stdlib::is_std(Path::new(&f.name)) {
            let text = sources.text(f.id).expect("registered");
            lazy::written(&tree.node, text, &consts, written);
        }
    }
    (PRELUDE_TYPE_MODULES.iter().zip(&names))
        .map(|((ty, _), ns)| {
            (ns.iter()).any(|&(n, konst)| match konst {
                true => written.consts.contains(&(*ty, n)),
                false => written.idents.contains(n),
            })
        })
        .collect()
}

/// A `LAZY_STD_USES` line of loaded std file `file` waiting to be followed: its path, where it
/// is written, and what reaches it once read (`lazy_line`). A file's syntax is read before any
/// line is dropped, as a line's gated impls are known by the other lines of its file.
struct Pending {
    file: usize,
    key: Vec<String>,
    span: Span,
    line: Option<lazy::Line>,
}

/// The `LAZY_STD_USES` line `key` of loaded std file `k` (`lazy::line`); only named items and
/// gated impls reach a lazy line (`lazy::tests`).
fn lazy_line(ld: &Loading<'_>, k: usize, ast_files: &[ast::File], key: &[String]) -> lazy::Line {
    let f = &ld.loaded.files[k];
    let text = crate::stdlib::file(Path::new(&f.name)).expect("a std file");
    let file = (ast_files.iter().find(|a| a.file == f.id)).expect("std builds");
    let (Some(module), [key]) = (f.module.get(1), key) else {
        unreachable!("a lazy line is a std module's one-segment path")
    };
    lazy::line(&ld.loaded.trees[k].node, text, file, module, key)
        .expect("reached by named items and gated impls")
}

/// Follows each `pending` line of `LAZY_STD_USES` whose module is loaded another way, which an
/// item of its file reaches that a file outside std names, or whose gated traits' methods such
/// a file names (no std file `use`s an item reaching a lazy line, and a gated impl reaching
/// another lazy line of its file is gated by a module that loads the other's: `lazy::tests`).
/// `written` is what the files outside std write (`prelude_named`), read before any line is
/// pending. Returns
/// whether it followed one, so that what it loaded is followed in turn; the lines left are
/// those nothing reaches, each read.
fn follow_lazy(
    ld: &mut Loading<'_>,
    pending: &mut Vec<Pending>,
    ast_files: &[ast::File],
    sources: &mut SourceMap,
    written: Option<&lazy::Written>,
) -> bool {
    if pending.is_empty() {
        return false;
    }
    let written =
        written.expect("a pending line is lazy, and lazy loading read the prelude types' names");
    let mut followed = false;
    let mut i = 0;
    while i < pending.len() {
        let k = pending[i].file;
        let target = lazy::lazy_use(&ld.loaded.files[k].module, &pending[i].key);
        let target = [
            crate::stdlib::NAME.to_string(),
            target.expect("a lazy line").to_string(),
        ];
        let follow = ld.by_module.contains_key(&target[..]) || {
            if pending[i].line.is_none() {
                pending[i].line = Some(lazy_line(ld, k, ast_files, &pending[i].key));
            }
            let line = pending[i].line.as_ref().expect("just read");
            (line.reach.items.iter())
                .chain(line.traits.iter().flat_map(|g| g.methods.iter()))
                .any(|n| written.idents.contains(*n))
        };
        if !follow {
            i += 1;
            continue;
        }
        let p = pending.remove(i);
        let base = ld.loaded.bases[p.file].clone();
        if let Some(target) = ld.resolve(&p.key, p.span, &base, Some(p.file), sources) {
            ld.loaded.files[p.file].uses.insert(p.key, target);
        }
        followed = true;
    }
    followed
}

/// The prelude and the std modules `uses` load, the `use` lines of the Core W file at `path`
/// (syntax.md "Modules"), and what their own `use` lines reach (with those every surface
/// program loads, `PRELUDE_TYPE_MODULES` and `IMPLICIT_STD_MODULES`, only when they reach a
/// module outside std; decision 6791), elaborated, with each module's committed `.iface`: what the file's
/// items parse beside. Fills each imported item's Core W name in `uses`; an entry naming no
/// item of its module is S-Name. The program stays a Core W one: its messages name each item
/// it imports by the name it binds, and the rest by their Core W names.
pub fn elaborate_uses(
    path: &str,
    uses: &mut [crate::syntax::Use],
    loader: &dyn Loader,
    sources: &mut SourceMap,
    headers: bool,
) -> Lowered {
    let prelude = parsed_prelude(sources);
    let opts = LoadOptions {
        headers,
        ..LoadOptions::default()
    };
    let kept = (StdLowering::Kept, None);
    let (elab, lowered, _) =
        elaborate_files(path, Root::Uses(uses), loader, sources, prelude, opts, kept)
            .expect("uncancellable");
    let lowered = lowered?;
    let names = elab.names.expect("a lowered program has names");
    let mut errors = Vec::new();
    for u in uses.iter_mut() {
        for item in &mut u.items {
            let at = ItemPath(u.path.iter().chain(&item.path).cloned().collect());
            match names.core(&at) {
                Some(core) => item.core = core.to_string(),
                None => errors.push(SurfaceError::new(
                    SRule::Name,
                    item.span,
                    format!("`{at}` is not an item of `{}`", u.path.join("::")),
                )),
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    // An imported item is named in the file as the file binds it; another std item by its
    // surface path (decision 2500).
    let mut imports = names.imports().clone();
    let user = (uses.iter())
        .flat_map(|u| u.items.iter().map(move |i| (u, i)))
        .map(|(u, i)| (u.path.iter().chain(&i.path).cloned().collect::<Vec<_>>(), i))
        .map(|(path, i)| (path.join("::"), i.name.clone()));
    imports.insert(FileId::USER, user.collect());
    sources.set_names(names.renamed().chain([receiver()]), imports);
    Ok(lowered)
}

/// A committed `.iface`'s `pub fn` entries by Core W name: each one's header and lines.
pub type Entries = BTreeMap<String, (String, Vec<String>)>;

/// A program file's committed `.iface` (R-Interface): the file, the `.iface` path as shown,
/// whether the file is read as a header, and its `pub fn` entries (`entries`). The rest of the
/// text is the package's check's (`package::Packages`).
pub struct Committed {
    pub file: FileId,
    pub iface: String,
    pub header: bool,
    /// Its text, when the file has one, whose entries are read the first time they are asked
    /// for: a program reads the entries of the files whose functions it lowers or publishes.
    text: Option<String>,
    entries: OnceLock<Arc<Entries>>,
}

impl Committed {
    /// Its `pub fn` entries by Core W name, none when the file has no `.iface`.
    pub fn entries(&self) -> &Entries {
        self.entries.get_or_init(|| match &self.text {
            Some(text) => entries_of(Path::new(&self.iface), text),
            None => Arc::default(),
        })
    }
}

/// The entries of the `.iface` text `text` at `path`: a std module's read once per process, its
/// text being the binary's own.
fn entries_of(path: &Path, text: &str) -> Arc<Entries> {
    static STD: [OnceLock<Arc<Entries>>; FILES.len()] = [const { OnceLock::new() }; FILES.len()];
    let read = || {
        let entries = crate::check::interface_entries(text).into_iter();
        let entries = entries.map(|(name, header, lines)| {
            let lines = lines.into_iter().map(str::to_string).collect();
            (name.to_string(), (header.to_string(), lines))
        });
        Arc::new(entries.collect())
    };
    match Embedded::of(path, text) {
        Some(std) => STD[std.index()].get_or_init(read).clone(),
        None => read(),
    }
}

/// The committed `.iface` of each program file in a package, by `files`' order (`roots`: each
/// one's package root); with `headers`, a std module that has one, in a program whose entry is
/// of another package (its root is `entry_root`, `None` outside every package), becomes a
/// header (`SourceFile::header`). The entry is `FileId::ENTRY` when it is a surface file; a
/// Core W file's `use` lines load only modules (decision 2441). A file in a package without
/// one has an empty one: its `pub fn`s are unpublished.
pub fn committed_interfaces(
    files: &mut [SourceFile],
    roots: &[Option<PathBuf>],
    entry_root: Option<&Path>,
    loader: &dyn Loader,
    headers: bool,
) -> Vec<Committed> {
    let same = |a: &Path, b: &Path| a == b || same_file(a, b);
    let mut out = Vec::new();
    for (i, f) in files.iter_mut().enumerate() {
        let Some(root) = roots.get(i).cloned().flatten() else {
            continue;
        };
        let iface = Path::new(&f.name).with_extension("iface");
        let text = loader.load(&iface);
        let other = entry_root.is_none_or(|entry| !same(entry, &root));
        // Only std's `.iface` files are the binary's own: another package's may be stale.
        let std = crate::stdlib::is_std(Path::new(&f.name));
        // A module declaring a `const fn` is read whole: another package's `const` runs that
        // function's body and whatever it may reach of the module (core.md R-Comptime clause 8).
        let evaluable = |t: &str| t.lines().any(|l| l.starts_with("pub const fn "));
        f.header = headers
            && std
            && f.id != FileId::ENTRY
            && other
            && text.as_deref().is_some_and(|t| !evaluable(t));
        out.push(Committed {
            file: f.id,
            iface: iface.to_string_lossy().into_owned(),
            header: f.header,
            text,
            entries: OnceLock::new(),
        });
    }
    out
}

/// What `prog`'s packages commit (`Program::interfaces`): each `pub fn` of a file with a
/// committed `.iface` is declared by its entry, or unpublished when it has none.
pub fn declare(
    prog: &Program,
    sm: &SourceMap,
    committed: &[Committed],
) -> crate::syntax::Interfaces {
    let mut out = crate::syntax::Interfaces::default();
    for f in prog.fns.iter().filter(|f| f.public) {
        let file = sm.range(f.span).0;
        let Some(c) = committed.iter().find(|c| c.file == file) else {
            continue;
        };
        match c.entries().get(&f.name) {
            Some((header, lines)) => {
                let entry = crate::syntax::IfaceEntry {
                    iface: c.iface.clone(),
                    header: header.clone(),
                    lines: lines.clone(),
                    evaluable: crate::check::interface_fn_mark(header).0,
                    opaque: c.header,
                };
                out.entries.insert(f.name.clone(), entry);
            }
            None => {
                out.unpublished.insert(f.name.clone(), c.iface.clone());
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::{FILES, ROOT};

    /// Every std module parses without errors, so `std_tree` serves it, and the tree it serves
    /// is the one a parse under any file id gives; `Embedded::of` names no other text at the
    /// path, nor the text at a path outside `ROOT`.
    #[test]
    fn tree_is_each_std_module_parse() {
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let path = Path::new(ROOT).join(file);
            let (node, errors) = parse::parse(FileId::User(7), text);
            assert!(errors.is_empty(), "{file}: {errors:?}");
            let std = Embedded::of(&path, text).expect("embedded");
            assert_eq!(std_tree(std).as_deref(), Some(&node), "{file}");
            assert_eq!(Embedded::of(&path, &format!("{text}\n")), None, "{file}");
            assert_eq!(
                Embedded::of(&Path::new("std").join(file), text),
                None,
                "{file}"
            );
        }
    }

    /// Std's base is built from std's own descriptions of its modules (`std_files`): what a
    /// program loading all of std describes them as, in a package or none, std read as headers
    /// or whole, so no program is an input of the base.
    #[test]
    fn std_files_are_what_a_program_loads() {
        let script = "use std::map::{HashMap};\n\nfn main() -> u64 with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    m.insert(1, 2);\n    m.len()\n}\n";
        let shop = Path::new("examples/pkg/shop/main.weir");
        let shop_src = std::fs::read_to_string(shop).expect("examples/pkg/shop");
        for (path, src) in [
            ("/tmp/script.weir", script),
            ("examples/pkg/shop/main.weir", &shop_src),
        ] {
            for headers in [true, false] {
                let opts = LoadOptions {
                    headers,
                    std: StdLoad::Whole,
                    ..LoadOptions::default()
                };
                let mut sources = SourceMap::default();
                let loader = crate::package::Std(&crate::package::FsLoader);
                let (elab, _) = elaborate(path, src, &loader, &mut sources, opts);
                let loaded: Vec<&SourceFile> = (elab.files.iter())
                    .filter(|f| f.id.embedded().is_some())
                    .collect();
                let mut std: Vec<Embedded> = (loaded.iter())
                    .map(|f| Embedded::at(Path::new(&f.name)).expect("embedded"))
                    .collect();
                std.sort_unstable_by_key(|e| e.index());
                assert!(std.len() > 3, "{path}");
                let (own, _) = std_files(&std, headers, &mut SourceMap::default());
                for o in &own {
                    let f = loaded.iter().find(|f| f.id == o.id).expect("loaded");
                    let at = format!("{path} {}", o.name);
                    assert_eq!(
                        (&f.name, &f.module, &f.uses),
                        (&o.name, &o.module, &o.uses),
                        "{at}"
                    );
                    assert_eq!(
                        (&f.rooted, &f.deps, f.header),
                        (&o.rooted, &o.deps, o.header),
                        "{at}"
                    );
                    assert_eq!(f.unsafe_denied, o.unsafe_denied, "{at}");
                }
                assert!(own.iter().any(|o| o.header) == headers, "{path}");
            }
        }
    }

    /// No std file writes the identifier `std`, so none roots a path at std (its paths are
    /// package-relative), and `elaborate_files` reads none for an embedded one.
    #[test]
    fn std_files_root_no_path() {
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let std = Embedded::of(&Path::new(ROOT).join(file), text).expect("embedded");
            let tree = std_tree(std).expect("parsed");
            let mut idents: Vec<&lex::Token> = Vec::new();
            tree.each_token(&mut |t| idents.extend((t.kind == lex::TokenKind::Ident).then_some(t)));
            assert!(
                idents.iter().all(|t| t.text(text) != crate::stdlib::NAME),
                "{file}"
            );
            assert!(rooted_paths(&tree, text, FileId::User(7), |s| s == "std").is_empty());
        }
    }

    /// `file` with every body emptied, as a declarations parse builds it (`ast::Bodies::Skip`).
    fn declarations(mut file: ast::File) -> ast::File {
        fn empty(b: &mut ast::Block) {
            b.stmts.clear();
            b.tail = None;
        }
        for item in &mut file.items {
            match &mut item.kind {
                ast::ItemKind::Fn(f) => empty(&mut f.body),
                ast::ItemKind::Extern(x) => x.body.iter_mut().for_each(empty),
                ast::ItemKind::Handler(h) => {
                    h.clauses.iter_mut().for_each(|c| empty(&mut c.body));
                    h.finally.iter_mut().for_each(|f| empty(&mut f.body));
                }
                ast::ItemKind::Trait(t) => t.provided.iter_mut().for_each(|m| empty(&mut m.body)),
                ast::ItemKind::Impl(i) => {
                    i.methods.iter_mut().for_each(|(_, m)| empty(&mut m.body))
                }
                ast::ItemKind::Struct(s) => s.drop.iter_mut().for_each(|d| empty(&mut d.body)),
                ast::ItemKind::Effect(_)
                | ast::ItemKind::Limit(_)
                | ast::ItemKind::Enum(_)
                | ast::ItemKind::Const(_)
                | ast::ItemKind::Builtin(_) => {}
            }
        }
        file.bodies = Bodies::Skip;
        file
    }

    /// What a program declaring only what it reaches reads of each std file is what a whole
    /// parse gives: the declarations tree holds every token, and builds the whole parse's AST
    /// with each body empty; each item parsed alone from its tokens is the whole parse's node,
    /// and builds alone as the whole file builds it (no std item writes an in-place length,
    /// whose `const` the file numbers); its words are in text order; and each lazy line of the
    /// file is reached as over the whole tree.
    #[test]
    fn std_items_parse_alone_as_in_their_file() {
        let id = FileId::User(7);
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let std = Embedded::of(&Path::new(ROOT).join(file), text).expect("embedded");
            let tree = std_tree(std).expect("parsed");
            let decls = std_declarations(std).expect("declared");
            assert_eq!(decls.tree.text(text), *text, "{file}");
            let whole = parse::build_std(id, text, &tree, Bodies::Parse);
            let declared = parse::build_std(id, text, &decls.tree, Bodies::Skip);
            assert!(declared == declarations(whole.clone()), "{file}");
            let nodes: Vec<&cst::Node> = (tree.child_nodes())
                .filter(|n| n.kind != cst::SyntaxKind::Use)
                .collect();
            assert_eq!(nodes.len(), whole.items.len(), "{file}: an in-place length");
            for (n, item) in nodes.into_iter().zip(&whole.items) {
                let alone = decls.item(n.lo);
                assert!(alone.node == *n, "{file} at {}", n.lo);
                assert!(decls.build(id, n.lo) == *item, "{file} at {}", n.lo);
                assert!(alone.words.windows(2).all(|w| w[0].0 < w[1].0), "{file}");
            }
            let module = file.strip_suffix(".weir").expect("a module");
            for (_, key) in lazy::LAZY_STD_USES.iter().filter(|(m, _)| *m == module) {
                let reach = |tree: &cst::Node, ast: &ast::File| {
                    lazy::line(tree, text, ast, module, key).map(|l| (l.reach, l.traits))
                };
                assert!(
                    reach(&tree, &whole) == reach(&decls.tree, &declared),
                    "{file} {key}"
                );
            }
        }
    }

    /// A rejected program's surface errors print one per line (`impl Render for
    /// [SurfaceError]`), with no line break before the first or after the last.
    #[test]
    fn surface_errors_render_one_per_line() {
        let src = "fn main() -> Int { x + y }\n";
        let an = crate::Analysis::new_surface("t.weir", src, &NoFiles);
        let Err(failure @ crate::Failure::Surface(errs)) = an.program() else {
            panic!("`{src}` is rejected by elaboration");
        };
        assert!(errs.len() >= 2, "{errs:?}");
        let shown = an.sources().show(failure).to_string();
        assert_eq!(shown.lines().count(), errs.len(), "{shown}");
        assert!(
            !shown.starts_with('\n') && !shown.ends_with('\n'),
            "{shown:?}"
        );
    }
}
