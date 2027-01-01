//! The surface front end (docs/surface.md): parses `.weir` files into lossless trees, lowers
//! their typed view (`ast`) to Core W and inserts implicit drops and unwind guards. Every lowered
//! node keeps the span of the surface construct it comes from, counted from its item's surface
//! anchor, so the Core W checker's diagnostics render at surface positions.

pub mod core_nav;
pub mod drops;
mod idle;
mod lazy;
mod load;
pub mod lower;
pub mod nav;
mod partial;
mod poison;
pub mod read;

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock};

use self::load::{Loading, Root, place, same_file, std_file, std_uses};
#[cfg(test)]
pub(crate) use self::lower::VIEW_METHODS;
pub use self::lower::builtin_methods;
pub(crate) use self::lower::{ROUTES, Route, RouteKind, RowUse, TraitMethod};
use self::nav::Nav;
pub use self::partial::PartialTypes;
use self::read::ast::{self, Bodies};
use self::read::{cst, lex, parse};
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
        Forward => "S-Forward",
        Inline => "S-Inline",
        UnusedVar => "S-UnusedVar",
        UnusedImport => "S-UnusedImport",
        UnusedMut => "S-UnusedMut",
        UnusedItem => "S-UnusedItem",
        UnusedHandler => "S-UnusedHandler",
        ManualMap => "S-ManualMap",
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
            SRule::UnusedItem | SRule::ManualMap => v == Verdict::Accepted,
            SRule::Match | SRule::UnusedVar | SRule::UnusedMut | SRule::UnusedHandler => true,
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
            | SRule::Forward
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
    pub tag: Option<Tag>,
    /// `S-Cap` for a capability its unit lacks: what `fold_lacks` reports once per unit and
    /// capability.
    pub lack: Option<Box<Lack>>,
}

/// An LSP `DiagnosticTag`: a warning about code that does nothing marks it `Unnecessary`, which
/// an editor fades (design decision 91).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tag {
    Unnecessary,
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
/// `match`) is not marked either. A pattern, an assignment's target and a place under a borrow
/// have no mark.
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

    /// Whether the file at `path` is a doc test's program (`doc::doctest`): its package's root
    /// `main`, which no manifest line grants `unsafe` (S-Unsafe). `false`, the default, for
    /// every file of every other load.
    fn doc_test(&self, _path: &Path) -> bool {
        false
    }

    /// Whether the module at `path` is read whole beside the entry where the entry's imports
    /// are read by their entries (`LoadOptions::imports`): one blessed with it
    /// (`package::load_to_bless`). `false`, the default, in every other load.
    fn beside_entry(&self, _path: &Path) -> bool {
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
    /// The entry's package's other modules are read by their committed entries alone (§11
    /// "One module"): `weir check --lib` judges the entry's items, not its imports' bodies.
    pub imports: bool,
    /// What of std is loaded and elaborated.
    pub std: StdLoad,
    /// What a program whose lowering fails keeps beside its errors.
    pub partial: Partial,
    /// The committed `.iface`s of the entry's package are not read, so a call of one of its
    /// `pub fn`s sees the callee's body, as a private one's does: what `weir interface --bless`
    /// writes is a function of the package's bodies alone, never of the files it replaces;
    /// with `imports`, the entry's own alone is not.
    pub blessing: bool,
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
    /// Whether it is in a package: `module` then starts with the package's name, and its `use`
    /// paths after it.
    pub package: bool,
    /// A header (§11): a module of the embedded std, in a program of another package, or a
    /// module of the entry's package that `LoadOptions::imports` reads so (`is_import`), read
    /// for its declarations and its committed `pub fn` entries; the bodies its consumers' check
    /// needs none of are not loaded.
    pub header: bool,
    /// Where the first `use` line or rooted path that loads it stands; the entry's own start.
    pub imported: Span,
    /// `Some` when the file is in a package whose manifest does not permit `unsafe` in its
    /// module: each `unsafe` form in it is S-Unsafe.
    pub unsafe_denied: Option<UnsafeDenied>,
}

impl SourceFile {
    /// Whether it is a header of the entry's package (`LoadOptions::imports`), not std's.
    pub fn is_import(&self) -> bool {
        self.header && !crate::stdlib::is_std(Path::new(&self.name))
    }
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
    /// Per handler with no `Alloc`, the fix that adds it to its row.
    pub alloc_rows: BTreeMap<ItemId, EditFix>,
    /// Each named row written in a `with` row, by its file and offset there.
    pub(crate) row_uses: HashMap<(FileId, u32), lower::RowUse>,
    /// Each function an impl's method with type parameters is, by its Core W name, with what its
    /// trait says of it.
    pub(crate) trait_methods: BTreeMap<String, lower::TraitMethod>,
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

    /// The fix that adds `Alloc` to the row of the handler lowered as `item`, if it has none.
    pub fn alloc_row_fix(&self, item: ItemId) -> Option<&EditFix> {
        self.records.alloc_rows.get(&item)
    }

    /// What the trait of the impl's method with type parameters that function `core` is says of
    /// it; `None` of any other function.
    pub(crate) fn trait_method(&self, core: &str) -> Option<&lower::TraitMethod> {
        self.records.trait_methods.get(core)
    }

    /// The named row written at `at`, a capability parameter's place, if one is.
    pub(crate) fn row_use(&self, sources: &SourceMap, at: Span) -> Option<&lower::RowUse> {
        if self.records.row_uses.is_empty() {
            return None;
        }
        self.records.row_uses.get(&(at.file, sources.offset(at)))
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
#[cfg(test)]
pub(crate) fn elaborate(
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

/// Elaborates the program whose entry file is `entry_path` with text `entry_src`, loading the
/// modules it `use`s through `loader`, which answers for std's files too (`package::Std` wraps a
/// caller's loader so), std's modules lowered as `lowering` says: what `elaborate` describes,
/// or `Err`, holding the base of std's lowering another thread builds (`lower::StdBase`), when
/// `cancel` becomes true while it waits.
pub(crate) fn elaborate_with(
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
    /// Where each `const` of the file is lifted and its number, asked of the few files that have
    /// one (`number`).
    numbers: OnceLock<HashMap<u32, usize>>,
}

/// An item of an embedded std file, parsed whole (`parse::parse_item`): the tree a parse of
/// its file gives it, and its words.
pub(crate) struct StdItem {
    pub node: cst::Node,
    /// Its identifiers, and the key of each token the lowerer turns into a call of std
    /// (`lazy::trigger`), each with its offset, in text order: what the declaration passes'
    /// reach reads of it (`lower::items::materialise`).
    pub words: Box<[Word]>,
}

/// The declarations of embedded std file `std` (`StdDeclarations`), when it lexes and parses
/// without errors.
pub(crate) fn std_declarations(std: Embedded) -> Option<&'static StdDeclarations> {
    static DECLARATIONS: [OnceLock<Option<StdDeclarations>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    DECLARATIONS[std.index()]
        .get_or_init(|| StdDeclarations::read(std.text()))
        .as_ref()
}

impl StdDeclarations {
    /// The declarations of `text`, when it lexes and parses without errors.
    fn read(text: &'static str) -> Option<StdDeclarations> {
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
            numbers: OnceLock::new(),
        })
    }

    /// The tree of its declarations, each body kept as tokens.
    pub(crate) fn tree(&self) -> &cst::Node {
        &self.tree
    }

    /// The item whose declaration `lo` is in (where `ast::Item::span` starts, after its inline
    /// hint), parsed whole once per process.
    pub(crate) fn item(&self, lo: u32) -> &StdItem {
        self.indexed_item(lo).1
    }

    fn indexed_item(&self, lo: u32) -> (usize, &StdItem) {
        let after = self.at.partition_point(|(at, _)| *at <= lo);
        let k = after.checked_sub(1).expect("an item of the file");
        let item = self.items[k].get_or_init(|| {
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
                _ => words.extend(lazy::trigger(n, t, self.text).map(|key| (t.lo, key))),
            });
            StdItem {
                node,
                words: words.into_boxed_slice(),
            }
        });
        (k, item)
    }

    /// The item whose declaration starts at `lo`, built whole as file `file`'s
    /// (`parse::build_std_item`): what the declaration passes lower of an item the reach takes.
    pub(crate) fn build(&self, file: FileId, lo: u32) -> (ast::Item, Vec<ast::Item>) {
        let (index, item) = self.indexed_item(lo);
        parse::build_std_item(file, self.text, &item.node, index, &|at| self.number(at))
    }

    /// The number a build of the whole file gives the `const` lifted at `at`, which a committed
    /// interface may name.
    pub(crate) fn number(&self, at: u32) -> usize {
        let read = || {
            let toks = self.tokens.to_vec();
            let (tree, _) =
                parse::parse_tokens(FileId::OUTSIDE, self.text, toks, Vec::new(), Bodies::Parse);
            parse::std_numbers(self.text, &tree).into_iter().collect()
        };
        self.numbers.get_or_init(read)[&at]
    }
}

/// Whether `s` can be a segment of a module path: an identifier without `__`, which Core W
/// names reserve (§11).
pub(crate) fn is_module_segment(s: &str) -> bool {
    ItemPath::parse(s).is_some_and(|p| p.0.len() == 1) && !s.contains("__")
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
            lower::Made::Caller { name, op } => out.push(Generated::Local {
                name: name.clone(),
                alone: format!("the caller of `{op}`"),
                inline: format!("the caller of {op}"),
            }),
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
            lower::Made::Lockstep(l) => out.push(Generated::Lockstep(l.clone())),
            lower::Made::Index { name, at } => out.push(Generated::Local {
                name: name.clone(),
                alone: format!("the index of the `for` loop at line {}", line(*at)),
                inline: "index".to_string(),
            }),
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
    let load::Loaded {
        mut files,
        roots_of,
        parse_errors,
        module_errors: mod_errors,
        mut ast_files,
        mut std_whole,
        implicit,
        written,
        lazy,
        outside_std,
        over_kept,
    } = Loading::load(entry_path, root, loader, opts, lowering, sources);
    // A Core W entry is no loaded file: its package is its directory's (decision 2441).
    let core_entry = core.then(|| loader.package(entry_dir)).flatten();
    let entry_root = match core {
        true => core_entry.as_ref().map(|p| p.root.clone()),
        false => roots_of.first().cloned().flatten(),
    };
    let packages = package_of(&files, &roots_of, core_entry);
    let committed =
        committed_interfaces(&mut files, &roots_of, entry_root.as_deref(), loader, opts);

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
    // Every std file comes through `loader` as the embedded text, so std's set is the key.
    let kept = match over_kept {
        true => Some(std_base(&std_whole, opts.headers, loader, cancel)?),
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
    let (nav, names, mut warnings, lowered) =
        ready.lower(sources, &ast_files, &prelude, &opaque, &none, &judged);
    let nav = Arc::new(nav);
    // Every message, a surface error's too, names items as the author writes them: a Core W
    // file's author writes Core W names.
    if !core {
        sources.set_names(names.renamed().chain([receiver()]), names.imports().clone());
    }
    let (mut errors, partial) = match lowered.map(|l| ready.program(l, &names, sources)) {
        Ok(Ok((program, values))) => {
            warnings.extend(idle::idle_withs(&program, &judged));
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
/// embedded std modules it loads, in std's order, read as headers when `headers`, their files
/// read through `loader`'s answers for std (`StdOnly`): the one an analysis of this process
/// holds for the same modules, else the one lowering them alone builds; `Err`, holding it, once
/// `cancel` is set while it waits for that build.
fn std_base(
    std: &[Embedded],
    headers: bool,
    loader: &dyn Loader,
    cancel: Option<&AtomicBool>,
) -> Result<lower::KeptBase, lower::KeptBase> {
    let key = lower::StdKey {
        modules: std.iter().map(|e| e.index() as u32).collect(),
        headers,
    };
    let build = || {
        let mut sources = SourceMap::default();
        let prelude = parsed_prelude(&mut sources);
        let (files, committed) = std_files(std, headers, loader, &mut sources);
        let trees: Vec<ast::File> = std.iter().filter_map(|&e| std_file(e)).collect();
        let opaque = lower::Opaque::new(&committed);
        lower::StdBase::build(&files, &sources, &trees, prelude, &opaque)
    };
    lower::StdBase::cached(key, build, cancel)
}

/// What std's base reads std's files through: their texts and committed `.iface` files from the
/// embedded std itself, as `package::Std` answers them, no file a doc test's, and only the
/// package of a directory under std asked of the loader a program is elaborated through, which
/// answers it for std (`elaborate_with`): std's place as a package comes from its manifest, which
/// `package` parses, above this layer.
struct StdOnly<'a>(&'a dyn Loader);

impl Loader for StdOnly<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        crate::stdlib::file(path).map(str::to_string)
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        crate::stdlib::is_std(dir).then(|| self.0.package(dir))?
    }
}

/// What a program loading the embedded std modules `std` describes them as, read as headers
/// when `headers`, and their committed `.iface` files, their texts added to `sources`, read
/// through `std_loader`'s answers for std: std's alone decide them, so no program is an input
/// of std's base.
fn std_files(
    std: &[Embedded],
    headers: bool,
    std_loader: &dyn Loader,
    sources: &mut SourceMap,
) -> (Vec<SourceFile>, Vec<Committed>) {
    let loader = StdOnly(std_loader);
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
                package: at.root.is_some(),
                header: false,
                imported: file_start(e.file_id()),
                unsafe_denied: at.unsafe_denied,
            }
        })
        .collect();
    let root = Some(PathBuf::from(crate::stdlib::ROOT));
    let roots = vec![root; files.len()];
    let opts = LoadOptions {
        headers,
        std: StdLoad::Whole,
        ..LoadOptions::default()
    };
    let committed = committed_interfaces(&mut files, &roots, None, &loader, opts);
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
        crate::syntax::derive_tables(&mut program);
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
            .filter(|f| program.absent.fns.contains(&f.name))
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

/// The prelude and the std modules `uses` load, the `use` lines of the Core W file at `path`
/// (syntax.md "Modules"), and what their own `use` lines reach (not those every surface
/// program loads, `PRELUDE_TYPE_MODULES` and `IMPLICIT_STD_MODULES`, unless reached; decision
/// 6791), elaborated, with each module's committed `.iface`: what the file's
/// items parse beside. Fills each imported item's Core W name in `uses`; an entry naming no
/// item of its module is S-Name. The program stays a Core W one: its messages name each item
/// it imports by the name it binds, and the rest by their Core W names.
pub(crate) fn elaborate_uses(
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
/// one's package root), none for the entry's package when `opts` is `blessing`; with
/// `headers`, a std module that has one, in a program whose entry is of another package (its
/// root is `entry_root`, `None` outside every package), becomes a header
/// (`SourceFile::header`), and with `imports` every other module of the entry's package. The entry is `FileId::ENTRY` when it is a surface file; a Core W
/// file's `use` lines load only modules (decision 2441). A file in a package without one has
/// an empty one: its `pub fn`s are unpublished.
pub fn committed_interfaces(
    files: &mut [SourceFile],
    roots: &[Option<PathBuf>],
    entry_root: Option<&Path>,
    loader: &dyn Loader,
    opts: LoadOptions,
) -> Vec<Committed> {
    let same = |a: &Path, b: &Path| a == b || same_file(a, b);
    let mut out = Vec::new();
    for (i, f) in files.iter_mut().enumerate() {
        let Some(root) = roots.get(i).cloned().flatten() else {
            continue;
        };
        let other = entry_root.is_none_or(|entry| !same(entry, &root));
        let import = opts.imports
            && !other
            && f.id != FileId::ENTRY
            && !loader.beside_entry(Path::new(&f.name));
        if opts.blessing && !other && !import {
            continue;
        }
        let iface = Path::new(&f.name).with_extension("iface");
        let text = loader.load(&iface);
        // Only std's `.iface` files are the binary's own: another package's may be stale.
        let std = crate::stdlib::is_std(Path::new(&f.name));
        // What answers about every item of std reads a module declaring a `const fn` whole; a
        // program's check, only those functions (`declared_whole`).
        let evaluable = |t: &str| t.lines().any(|l| l.starts_with("pub const fn "));
        f.header = match std {
            true => {
                opts.headers
                    && f.id != FileId::ENTRY
                    && other
                    && (text.as_deref())
                        .is_some_and(|t| opts.std != StdLoad::Whole || !evaluable(t))
            }
            false => import,
        };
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

/// The start of `file`, a span of no item.
fn file_start(file: FileId) -> Span {
    Span {
        file,
        item: ItemId::FILE,
        lo: 0,
        hi: 0,
    }
}

/// Whether a header's entry with this `header` line stands for its function, whose body is then
/// not loaded: any but a `const fn`'s, which another package's `const` runs (core.md R-Comptime
/// clause 8). A `const` whose run may go on into a function without its body has the program
/// loaded whole (`comptime::Unevaluated::Headers`).
fn declared_whole(header: &str) -> bool {
    crate::check::interface_fn_mark(header).0 != crate::syntax::Evaluable::Declared
}

/// What `prog`'s packages commit (`Program::interfaces`): each `pub fn` of a file with a
/// committed `.iface` is declared by its entry, or unpublished when it has none.
pub fn declare(
    prog: &Program,
    sm: &SourceMap,
    committed: &[Committed],
) -> crate::syntax::Interfaces {
    // What the lowering left of a header's functions is its to say.
    let mut out = crate::syntax::Interfaces {
        imports: (committed.iter())
            .filter(|c| c.header && !crate::stdlib::is_std(Path::new(&c.iface)))
            .map(|c| c.file)
            .collect(),
        // Std is under no ceiling.
        rows: (committed.iter())
            .filter(|c| !crate::stdlib::is_std(Path::new(&c.iface)))
            .filter_map(|c| c.text.as_deref())
            .flat_map(crate::check::interface_rows)
            .map(|(name, lines)| {
                let lines = lines.into_iter().map(str::to_string).collect();
                (name.to_string(), lines)
            })
            .collect(),
        unentered: prog.interfaces.unentered.clone(),
        run: prog.interfaces.run.clone(),
        ..Default::default()
    };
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
                    opaque: c.header && declared_whole(header) && !out.run.contains(&f.name),
                };
                out.entries.insert(f.name.clone(), entry);
            }
            None if out.unentered.contains(&f.name) => {}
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
                let std_alone = crate::package::Std(&NoFiles);
                let (own, _) = std_files(&std, headers, &std_alone, &mut SourceMap::default());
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

    #[test]
    fn chain_reports_one_error_for_one_unknown_name() {
        for src in [
            "fn main() -> Bool { 0 <= missing < 5 }",
            "fn main() -> Bool { missing in 0..5 }",
            "fn main() requires 0 <= missing < 5 {}",
        ] {
            let an = crate::Analysis::new_surface("t.weir", src, &NoFiles);
            let Err(crate::Failure::Surface(errors)) = an.program() else {
                panic!("expected an unknown name in {src}");
            };
            assert_eq!(
                errors.iter().filter(|e| e.rule == SRule::Name).count(),
                1,
                "{errors:?}"
            );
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
