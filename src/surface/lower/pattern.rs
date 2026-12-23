//! Patterns (surface.md §5 "Patterns"): resolution of a `match`'s patterns (`resolve`) and their
//! compilation into a decision tree over flat Core W `match`es and integer, `char`, `Bool` and
//! string equality tests; a tree that would grow past `exact_budget` is compiled as a chain of
//! each arm's tests instead (`Tree::Test`), linear in the arms. Coverage (`coverage`) is judged
//! apart from both.
//! Pure: the tree names occurrences by their path from the scrutinee and decides what each
//! test binds; `expr.rs` emits it.

pub(super) mod constant;
mod coverage;
mod resolve;

pub(super) use coverage::{MAX_COVERAGE, coverage};
pub(super) use resolve::{enums_of, needs_type, not_a_borrow, resolve};

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use super::super::SRule;
use super::super::read::ast::Ident;
use crate::syntax::{IntTy, MAX_NESTING, Span, encode_bytes, encode_str};

/// A pattern with its variants resolved to Core W names and its shape checked. Subpatterns
/// are shared, so the compiler's matrices copy a cell in constant time.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Pat {
    /// `_` (`None`) or a binder.
    Any(Option<Ident>),
    Ctor {
        en: String,
        variant: String,
        span: Span,
        args: Vec<Rc<Pat>>,
    },
    /// A struct, irrefutable: its fields' patterns in declaration order (`_` for those `..`
    /// stands for). `written` is its name as the pattern writes it.
    Struct {
        st: String,
        written: String,
        span: Span,
        fields: Vec<String>,
        args: Vec<Rc<Pat>>,
    },
    /// An array of `args.len()` elements, irrefutable: each element's pattern, in index order.
    Array {
        span: Span,
        args: Vec<Rc<Pat>>,
    },
    /// A slice pattern over a view (`&[T]`, `&[u8]`): exactly the elements `prefix` when `rest`
    /// is `None`; else `prefix`, any number of elements (bound as a view by the rest's binder,
    /// when it has one), then `suffix`. `parts` binds the segments (`x @ ..[n]`), each its
    /// elements `_` in `prefix` or `suffix`, by the step to its view (`Front` or `Back`).
    Slice {
        span: Span,
        prefix: Vec<Rc<Pat>>,
        rest: Option<Option<Ident>>,
        suffix: Vec<Rc<Pat>>,
        parts: Vec<(Ident, SliceStep)>,
    },
    /// An integer interval `lo..=hi`, one value for a literal; `dom` is the values of the
    /// position's type, when known.
    Int {
        lo: i128,
        hi: i128,
        suf: Option<IntTy>,
        dom: Option<IntDom>,
        span: Span,
    },
    /// A `char` interval, tested as an integer one is, by scalar value.
    Char {
        lo: i128,
        hi: i128,
        span: Span,
    },
    Bool(bool, Span),
    /// A string literal's bytes (`bytes`: a byte-string literal's), equal to one value only.
    Str {
        value: Rc<[u8]>,
        bytes: bool,
        span: Span,
    },
    Or(Vec<Rc<Pat>>),
    /// `x @ p`.
    At(Ident, Rc<Pat>),
}

/// The `char`s: the scalar values, surrogates excluded.
const CHAR_DOM: [(i128, i128); 2] = [(0, 0xD7FF), (0xE000, 0x10FFFF)];

/// An integer type's values and name.
type IntDom = (i128, i128, &'static str);

impl Pat {
    pub(super) fn span(&self) -> Option<Span> {
        match self {
            Pat::Any(b) => b.as_ref().map(|b| b.span),
            Pat::Ctor { span, .. }
            | Pat::Struct { span, .. }
            | Pat::Array { span, .. }
            | Pat::Slice { span, .. }
            | Pat::Int { span, .. }
            | Pat::Char { span, .. }
            | Pat::Bool(_, span)
            | Pat::Str { span, .. } => Some(*span),
            Pat::Or(ps) => ps.iter().find_map(|p| p.span()),
            Pat::At(b, _) => Some(b.span),
        }
    }

    pub(super) fn is_any(&self) -> bool {
        matches!(self, Pat::Any(_))
    }
}

/// What a message calls a string literal pattern of kind `bytes`.
pub(super) fn str_shown(bytes: bool) -> &'static str {
    if bytes { "a byte string" } else { "a string" }
}

/// A string literal's value as a program writes it: `"…"`, `b"…"` when `bytes`.
pub(super) fn str_written(value: &[u8], bytes: bool) -> String {
    match bytes {
        true => format!("b\"{}\"", encode_bytes(value)),
        false => format!("\"{}\"", encode_str(&String::from_utf8_lossy(value))),
    }
}

/// A position inside the scrutinee: the steps from it, outermost first, each a field index or,
/// below a slice, a `SliceStep`'s code.
pub(super) type Occ = Vec<u32>;

/// A step from a slice to a part of it (`Tree::Slice`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum SliceStep {
    /// Element `i` from the start.
    Elem(u32),
    /// Element `len - j`, `j ≥ 1`.
    FromEnd(u32),
    /// The view of the elements after the first `k` and before the last `m`.
    Rest(u32, u32),
    /// A segment's view, of the elements from `lo` to `hi` from the start, `lo < hi`.
    Front(u32, u32),
    /// A segment's view, of the elements from `len - j` to `len - e`, `j > e`.
    Back(u32, u32),
}

const PART: u32 = 1 << 30;
const FROM_END: u32 = 2 << 30;
const REST: u32 = 3 << 30;

/// The most elements a slice pattern writes on one side of its rest, a segment's elements
/// included: `SliceStep::Rest`, `Front` and `Back` each hold two such counts in one step.
pub(super) const MAX_SIDE: usize = (1 << 15) - 1;

/// The most elements a slice pattern's segments (`x @ ..[n]`) stand for together. Each is a
/// `_` to coverage and the tree, whose cost grows with the square of a pattern's elements
/// times the arms beside it; a count costs a few bytes where the `_`s it replaces cost three
/// each, so the count is bounded: 2,000 arms beside `[x @ ..[256], ..]` take 19.5 s in a
/// debug build, beside `..[1024]` 225 s.
pub(super) const MAX_SEGMENTS: u64 = 256;

impl SliceStep {
    /// The step's code in an `Occ`. `Front` and `Back` share a tag, told apart by the order of
    /// their two counts, which a segment of at least one element makes unequal.
    pub(super) fn code(self) -> u32 {
        match self {
            SliceStep::Elem(i) => i,
            SliceStep::FromEnd(j) => FROM_END | j,
            SliceStep::Rest(k, m) => REST | k << 15 | m,
            SliceStep::Front(a, b) | SliceStep::Back(a, b) => PART | a << 15 | b,
        }
    }

    pub(super) fn of(code: u32) -> SliceStep {
        let (a, b) = ((code >> 15) & MAX_SIDE as u32, code & MAX_SIDE as u32);
        match code >> 30 {
            3 => SliceStep::Rest(a, b),
            2 => SliceStep::FromEnd(code & !FROM_END),
            1 if a < b => SliceStep::Front(a, b),
            1 => SliceStep::Back(a, b),
            _ => SliceStep::Elem(code),
        }
    }

    /// Whether the step reaches one element, not a view.
    pub(super) fn is_elem(self) -> bool {
        matches!(self, SliceStep::Elem(_) | SliceStep::FromEnd(_))
    }
}

/// A class of the lengths a slice column splits into (Rust's slice constructors): one length,
/// or every length from `prefix + suffix` on, whose elements are read as `prefix` from the start
/// and `suffix` from the end.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum SliceLen {
    Exactly(usize),
    AtLeast(usize, usize),
}

impl SliceLen {
    /// The elements a value of the class is read as.
    pub(super) fn arity(self) -> usize {
        match self {
            SliceLen::Exactly(n) => n,
            SliceLen::AtLeast(p, s) => p + s,
        }
    }

    /// The steps to those elements, in order: from the start, then from the end, the last
    /// one last.
    pub(super) fn steps(self) -> impl Iterator<Item = u32> {
        let (p, s) = match self {
            SliceLen::Exactly(n) => (n as u32, 0),
            SliceLen::AtLeast(p, s) => (p as u32, s as u32),
        };
        let ends = (0..s).map(move |k| SliceStep::FromEnd(s - k).code());
        (0..p).map(|i| SliceStep::Elem(i).code()).chain(ends)
    }
}

/// A cell of a slice column read as a slice pattern: a byte-string literal is the exact slice of
/// its bytes (`b"ab"` is `[b'a', b'b']`), so the two kinds are one domain.
pub(super) struct SliceCell {
    prefix: Vec<Rc<Pat>>,
    rest: Option<Option<Ident>>,
    suffix: Vec<Rc<Pat>>,
    parts: Vec<(Ident, SliceStep)>,
}

/// The values of `u8`, the elements of a byte view.
pub(super) const U8_DOM: IntDom = (0, 255, "u8");

/// `p` as a slice column's cell, each byte of a byte-string literal made by `byte`; `None` for
/// `_` and a pattern of another kind.
pub(super) fn slice_cell(p: &Pat, byte: &mut dyn FnMut(u8, Span) -> Rc<Pat>) -> Option<SliceCell> {
    match p {
        Pat::Slice {
            prefix,
            rest,
            suffix,
            parts,
            ..
        } => Some(SliceCell {
            prefix: prefix.clone(),
            rest: rest.clone(),
            suffix: suffix.clone(),
            parts: parts.clone(),
        }),
        Pat::Str {
            value,
            bytes: true,
            span,
        } => Some(SliceCell {
            prefix: value.iter().map(|b| byte(*b, *span)).collect(),
            rest: None,
            suffix: Vec::new(),
            parts: Vec::new(),
        }),
        _ => None,
    }
}

/// The byte `b` as a pattern of a byte view's element.
pub(super) fn byte_pat(b: u8, span: Span) -> Pat {
    Pat::Int {
        lo: i128::from(b),
        hi: i128::from(b),
        suf: None,
        dom: Some(U8_DOM),
        span,
    }
}

impl SliceCell {
    /// The cell's elements at a length of class `len`, `wild` for those its rest stands for;
    /// `None` when it holds no length of the class.
    pub(super) fn at(&self, len: SliceLen, wild: &Rc<Pat>) -> Option<Vec<Rc<Pat>>> {
        let (p, s) = (self.prefix.len(), self.suffix.len());
        let mid = match (&self.rest, len) {
            (None, SliceLen::Exactly(n)) if n == p => 0,
            (Some(_), SliceLen::Exactly(n)) if p + s <= n => n - p - s,
            (Some(_), SliceLen::AtLeast(lp, ls)) => (lp - p) + (ls - s),
            _ => return None,
        };
        let mut out = Vec::with_capacity(p + mid + s);
        out.extend_from_slice(&self.prefix);
        out.extend(std::iter::repeat_n(wild.clone(), mid));
        out.extend_from_slice(&self.suffix);
        Some(out)
    }

    /// The binders of views, each with the step to the view it binds: the segments', then
    /// the rest's, if it has one.
    pub(super) fn view_binds(&self) -> impl Iterator<Item = (Ident, u32)> + '_ {
        let (k, m) = (self.prefix.len() as u32, self.suffix.len() as u32);
        let rest = self.rest.clone().flatten();
        (self.parts.iter())
            .map(|(b, step)| (b.clone(), step.code()))
            .chain(rest.map(|b| (b, SliceStep::Rest(k, m).code())))
    }
}

/// How the cells of a slice column split its lengths (`SliceLen`), as Rust's pattern analysis
/// splits them: with a rest in some cell, the lengths below `L` one by one and every length from
/// `L` on as one class, `L` the greater of the longest exact length plus one and the most
/// elements any cell writes around its rest (the class's prefix grown to make up `L`); with
/// none, each exact length some cell writes, the others no cell holds.
pub(super) struct Split {
    /// The single lengths some cell holds, ascending.
    pub exact: Vec<usize>,
    /// Every length from the class's arity on, when a cell has a rest.
    pub var: Option<SliceLen>,
    /// The least length no class above holds, when there is one.
    pub gap: Option<usize>,
}

pub(super) fn split_lengths(cells: &[&SliceCell]) -> Split {
    let mut fixed: Option<usize> = None;
    let mut var: Option<(usize, usize)> = None;
    for c in cells {
        match c.rest {
            None => fixed = fixed.max(Some(c.prefix.len())),
            Some(_) => {
                let (p, s) = var.unwrap_or_default();
                var = Some((p.max(c.prefix.len()), s.max(c.suffix.len())));
            }
        }
    }
    let Some((p, s)) = var else {
        let mut exact: Vec<usize> = cells.iter().map(|c| c.prefix.len()).collect();
        exact.sort_unstable();
        exact.dedup();
        let gap = (0..).find(|n| exact.binary_search(n).is_err());
        return Split {
            exact,
            var: None,
            gap,
        };
    };
    let l = (p + s).max(fixed.map_or(0, |f| f + 1));
    let holds = |n: usize| {
        (cells.iter()).any(|c| match c.rest {
            None => c.prefix.len() == n,
            Some(_) => c.prefix.len() + c.suffix.len() <= n,
        })
    };
    Split {
        exact: (0..l).filter(|n| holds(*n)).collect(),
        var: Some(SliceLen::AtLeast(l - s, s)),
        gap: (0..l).find(|n| !holds(*n)),
    }
}

/// What the local holding a field of a tested variant is called.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Field {
    /// Nothing reads it: `_`.
    Wild,
    /// A test or a binding reads it: a fresh local, named in messages after the first row's
    /// binder there, if one binds it.
    Fresh(Option<String>),
    /// Only a binder of what holds it reads it, rebuilding the tested value from its fields: a
    /// fresh local, or `_` where a by-value `match` reads the value in place under a struct it
    /// does not take apart, which nothing rebuilds.
    Rebuild,
    /// The binder of the arm this case reaches at once.
    User(Ident),
}

impl Field {
    /// Whether a test or a binder reads the field (a rebuild slot moves nothing by itself).
    pub(super) fn is_read(&self) -> bool {
        !matches!(self, Field::Wild | Field::Rebuild)
    }
}

/// One variant a case tests, with the locals its fields go to.
#[derive(Clone, Debug)]
pub(super) struct Alt {
    pub variant: String,
    pub span: Span,
    pub fields: Vec<Field>,
}

/// One Core W arm: the variants it covers, several only when what follows reads none of
/// their fields (every field `Wild`), so the same subtree serves each.
#[derive(Clone, Debug)]
pub(super) struct Case {
    pub alts: Vec<Alt>,
    pub then: Tree,
}

/// One case of an integer test: the values `lo..=hi`, a literal of the row that first takes
/// them (`suf`, `span`), and their subtree.
#[derive(Clone, Debug)]
pub(super) struct IntCase {
    pub lo: i128,
    pub hi: i128,
    pub suf: Option<IntTy>,
    pub span: Span,
    pub then: Tree,
}

/// One case of a string test: the literal `value`, the row that first names it (`span`), and
/// its subtree.
#[derive(Clone, Debug)]
pub(super) struct StrCase {
    pub value: Rc<[u8]>,
    pub span: Span,
    pub then: Tree,
}

#[derive(Clone, Debug)]
pub(super) enum Tree {
    /// Arm `arm` matches; each binder is bound to its occurrence.
    Leaf {
        arm: usize,
        binds: Vec<(Ident, Occ)>,
    },
    /// Arm `arm`'s pattern matches if `tests` hold (`Test`'s), binding `binds`: it is taken if
    /// its guard is `true`, else `rest`, the rows after it, decides.
    Guard {
        arm: usize,
        binds: Vec<(Ident, Occ)>,
        tests: Vec<(Occ, Rc<Pat>)>,
        rest: Box<Tree>,
    },
    /// `if <every test holds> { then } else { els }`, a step of the chain a `match` too large
    /// for a tree compiles to: each test is a pattern with no binder, read through a shared
    /// borrow of its occurrence (`match &occ { V(..) => …, _ => false }`, `occ == 3`), so a
    /// failed test moves nothing and the rows after it read the value as it was.
    Test {
        tests: Vec<(Occ, Rc<Pat>)>,
        then: Box<Tree>,
        els: Box<Tree>,
    },
    /// A Core W `match` on `occ`, one case per variant of `en` or per set of variants that
    /// share their subtree, in declaration order of each case's first variant.
    Switch {
        occ: Occ,
        en: String,
        span: Span,
        cases: Vec<Case>,
    },
    /// `if occ == v₁ { … } else if lo <= occ && occ <= hi { … } … else { default }`: disjoint
    /// intervals in order of the first row taking each; with more than `INT_CHAIN`, a search
    /// over the sorted intervals (`matches.rs`). The values are `char`s' scalar values when
    /// `chars`. `bounds` are the type's values when known: a test drops a side at them. With
    /// no `default`, the intervals cover the type, and the last is the `else`.
    Int {
        occ: Occ,
        span: Span,
        chars: bool,
        bounds: Option<IntDom>,
        cases: Vec<IntCase>,
        default: Option<Box<Tree>>,
    },
    Bool {
        occ: Occ,
        span: Span,
        t: Box<Tree>,
        f: Box<Tree>,
    },
    /// `if occ == "a" { … } else if occ == "b" { … } … else { default }`: one equality test per
    /// distinct literal, in order of the first row naming each (`bytes`: byte strings, at a
    /// `&[u8]`; else strings, at a `Str`). No literal set covers the type, so `default` is
    /// always there.
    Str {
        occ: Occ,
        span: Span,
        bytes: bool,
        cases: Vec<StrCase>,
        default: Box<Tree>,
    },
    /// The struct at `occ`: its fields, in declaration order, are the occurrences `occ.i`,
    /// places under it; nothing is tested.
    Struct {
        occ: Occ,
        st: String,
        written: String,
        span: Span,
        then: Box<Tree>,
    },
    /// The array of `len` elements at `occ`: its elements are the occurrences `occ.i`, read
    /// by the element built-ins; nothing is tested.
    Array {
        occ: Occ,
        len: usize,
        span: Span,
        then: Box<Tree>,
    },
    /// The slice at `occ` by its length: `cases` one length each, ascending, `var` every length
    /// from its class's arity on, and `default` the lengths neither takes, which only `_` rows
    /// hold. A class's elements are the occurrences under `occ` its `SliceLen::steps` name, and
    /// a rest binder's view a `SliceStep::Rest` one, each read under the length the test proved.
    Slice {
        occ: Occ,
        span: Span,
        cases: Vec<(usize, Tree)>,
        var: Option<(SliceLen, Box<Tree>)>,
        default: Option<Box<Tree>>,
    },
    /// No arm matches.
    Fail,
}

impl Tree {
    /// The occurrence a node tests or takes apart, and the pattern first doing so; none for a
    /// leaf, a guard and a chain's step, and for a slice, which takes no box apart.
    pub(super) fn node(&self) -> Option<(&Occ, Span)> {
        match self {
            Tree::Switch { occ, span, .. }
            | Tree::Int { occ, span, .. }
            | Tree::Bool { occ, span, .. }
            | Tree::Str { occ, span, .. }
            | Tree::Struct { occ, span, .. }
            | Tree::Array { occ, span, .. } => Some((occ, *span)),
            Tree::Leaf { .. }
            | Tree::Guard { .. }
            | Tree::Test { .. }
            | Tree::Slice { .. }
            | Tree::Fail => None,
        }
    }
}

/// A `Tree::Slice`'s classes as the emitter reads them: its cases, `var` and `default`.
pub(super) type SliceCases<'t> = (
    &'t [(usize, Tree)],
    Option<&'t (SliceLen, Box<Tree>)>,
    Option<&'t Tree>,
);

/// The binders a row has bound so far, latest first, shared between the rows made from it.
#[derive(Debug, PartialEq, Eq, Hash)]
struct Binds {
    name: Ident,
    occ: Occ,
    rest: Option<Rc<Binds>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Row {
    pats: Vec<Rc<Pat>>,
    binds: Option<Rc<Binds>>,
    arm: usize,
}

impl Row {
    fn binds(&self) -> impl Iterator<Item = &Binds> {
        std::iter::successors(self.binds.as_deref(), |b| b.rest.as_deref())
    }

    fn all_any(&self) -> bool {
        self.pats.iter().all(|p| p.is_any())
    }
}

/// An error a pattern or the tree reports.
pub(super) type PatError = (SRule, Span, String);

/// A row's interval at an integer or `char` column, with its literal's suffix and span.
type Interval = (i128, i128, Option<IntTy>, Span);
/// The first row whose interval holds a segment, with that row's suffix and span.
type FirstRow = (usize, Option<IntTy>, Span);

/// An array pattern's kind, as a message names it: "a `[_; 3]`".
fn array_shown(len: usize) -> String {
    format!("a `[_; {len}]`")
}

/// Whether `p` binds a name.
pub(super) fn binds(p: &Pat) -> bool {
    match p {
        Pat::Any(b) => b.is_some(),
        Pat::At(..)
        | Pat::Slice {
            rest: Some(Some(_)),
            ..
        } => true,
        Pat::Slice { parts, .. } if !parts.is_empty() => true,
        Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => false,
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
            args.iter().any(|a| binds(a))
        }
        Pat::Slice { prefix, suffix, .. } => prefix.iter().chain(suffix).any(|a| binds(a)),
        Pat::Or(alts) => alts.iter().any(|a| binds(a)),
    }
}

/// The variants of each enum a pattern names, in declaration order, with their arities.
pub(super) type Enums = HashMap<String, Vec<(String, usize)>>;

/// Whether `p` has a struct, array or slice pattern anywhere: a position taken apart.
pub(super) fn has_struct(p: &Pat) -> bool {
    match p {
        Pat::Struct { .. } | Pat::Array { .. } | Pat::Slice { .. } => true,
        Pat::Ctor { args: ps, .. } | Pat::Or(ps) => ps.iter().any(|a| has_struct(a)),
        Pat::At(_, a) => has_struct(a),
        Pat::Any(_) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => false,
    }
}

/// The pattern cells compiling one `match` may visit (each step charges its matrix) once it is a
/// chain: only the positions whose variants an arm binds under are still tested as a tree, so
/// only a `match` binding under many positions, each in some arms only, reaches it (S-Match).
pub(super) const MAX_WORK: usize = 1 << 22;

/// The work past which a `match` is compiled as a chain of its arms' tests instead of a
/// decision tree: 64 steps per pattern node, and at least 2¹². A tree tests each position once
/// on a path, so it is the better code while it stays near its source's size; past this it is
/// growing faster than its source, exponentially at worst (`Bool` positions each of which some
/// rows leave `_`), while a chain is linear in it.
fn exact_budget(pats: &[Pat]) -> usize {
    (64 * pats.iter().map(nodes).sum::<usize>()).max(1 << 12)
}

/// The nodes of pattern `p`, each `x @` and or-pattern one.
fn nodes(p: &Pat) -> usize {
    1 + match p {
        Pat::Ctor { args, .. }
        | Pat::Struct { args, .. }
        | Pat::Array { args, .. }
        | Pat::Or(args) => args.iter().map(|a| nodes(a)).sum(),
        Pat::Slice { prefix, suffix, .. } => prefix.iter().chain(suffix).map(|a| nodes(a)).sum(),
        Pat::At(_, q) => nodes(q),
        Pat::Any(_) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => 0,
    }
}

/// An integer test with more values than this is a search over the sorted values whose leaves
/// are `else if` chains of at most this many (`matches.rs`), so its depth is
/// `O(INT_CHAIN + log n)`; the default subtree is emitted once per chain.
pub(super) const INT_CHAIN: usize = 32;

/// The distinct string literals one position's test may compare. Its `else if`s nest one a
/// literal, so it takes no more than a written chain may nest (`MAX_NESTING`, the parser's
/// bound): past it, checking the nest grows quadratically in time and memory (S-Match).
pub(super) const MAX_STR_CASES: usize = MAX_NESTING as usize;

/// The `else if` chains of the search `matches.rs` emits for an integer test of `n` values:
/// halves until a part has at most `INT_CHAIN`.
pub(super) fn int_chains(n: usize) -> usize {
    if n <= INT_CHAIN {
        1
    } else {
        int_chains(n / 2) + int_chains(n - n / 2)
    }
}

/// Compiles one pattern per arm, tried in order, into a decision tree, or past `exact_budget`
/// into a chain of each arm's tests (`Tree::Test`); mismatched pattern kinds in one position,
/// and a chain past `MAX_WORK`, go to `errors` (the latter at `span`). In a `by_value` `match`,
/// a binder of a tested position rebuilds it from its fields. An arm `guarded` falls through to
/// the rows after it when its guard is false. An arm not `reached` (`coverage`) is left out, so
/// no code of it is emitted however the `match` is compiled.
pub(super) fn compile(
    enums: &Enums,
    (pats, reached): (Vec<Pat>, &[bool]),
    guarded: Vec<bool>,
    by_value: bool,
    span: Span,
    errors: &mut Vec<PatError>,
) -> Tree {
    let budget = exact_budget(&pats);
    let rows: Vec<Row> = pats
        .into_iter()
        .enumerate()
        .filter(|(arm, _)| reached[*arm])
        .map(|(arm, p)| Row {
            pats: vec![Rc::new(p)],
            binds: None,
            arm,
        })
        .collect();
    let mut tried = Vec::new();
    let mut c = Compiler {
        enums,
        errors: &mut tried,
        by_value,
        guarded,
        work: 0,
        limit: budget,
        chain: false,
        wild: Rc::new(Pat::Any(None)),
    };
    let tree = c.compile(&[Vec::new()], &rows);
    if c.work <= budget {
        errors.append(&mut tried);
        return tree;
    }
    let guarded = std::mem::take(&mut c.guarded);
    let mut c = Compiler {
        enums,
        errors,
        by_value,
        guarded,
        work: 0,
        limit: MAX_WORK,
        chain: true,
        wild: Rc::new(Pat::Any(None)),
    };
    let tree = c.compile(&[Vec::new()], &rows);
    if c.work > MAX_WORK {
        let msg = format!(
            "`match` too large: its arms bind under so many positions, each tested by some arms \
             only, that compiling it takes more than {MAX_WORK} steps; split it into nested \
             `match`es"
        );
        c.errors.push((SRule::Match, span, msg));
        return Tree::Fail;
    }
    tree
}

struct Compiler<'a> {
    enums: &'a Enums,
    errors: &'a mut Vec<PatError>,
    by_value: bool,
    /// Per arm, whether it has a guard.
    guarded: Vec<bool>,
    /// Pattern cells visited so far.
    work: usize,
    /// The work past which compiling stops.
    limit: usize,
    /// Whether positions no arm binds under are tested by a chain of each row's tests
    /// (`Tree::Test`) rather than by the tree.
    chain: bool,
    /// `_`, shared by every column a test adds for fields no row names.
    wild: Rc<Pat>,
}

fn is_prefix(a: &[u32], b: &[u32]) -> bool {
    a.len() <= b.len() && a == &b[..a.len()]
}

/// `row` with column `c` replaced by `with`; a binder there binds `occ`.
fn replace(row: &Row, c: usize, with: &[Rc<Pat>], occ: &Occ) -> Row {
    let binds = match &*row.pats[c] {
        Pat::Any(Some(b)) => Some(Rc::new(Binds {
            name: b.clone(),
            occ: occ.clone(),
            rest: row.binds.clone(),
        })),
        _ => row.binds.clone(),
    };
    let mut pats = Vec::with_capacity(row.pats.len() + with.len() - 1);
    pats.extend_from_slice(&row.pats[..c]);
    pats.extend_from_slice(with);
    pats.extend_from_slice(&row.pats[c + 1..]);
    Row {
        pats,
        binds,
        arm: row.arm,
    }
}

/// `row` with each `x @ p` cell made `p`, `x` bound to its occurrence.
fn strip_at(row: &Row, occs: &[Occ]) -> Row {
    let mut r = row.clone();
    for (cell, occ) in r.pats.iter_mut().zip(occs) {
        while let Pat::At(b, p) = &**cell {
            r.binds = Some(Rc::new(Binds {
                name: b.clone(),
                occ: occ.clone(),
                rest: r.binds.take(),
            }));
            *cell = p.clone();
        }
    }
    r
}

impl Compiler<'_> {
    fn compile(&mut self, occs: &[Occ], rows: &[Row]) -> Tree {
        self.work += rows.len() * occs.len().max(1);
        if self.work > self.limit {
            return Tree::Fail;
        }
        let Some(r0) = rows.first() else {
            return Tree::Fail;
        };
        if (rows.iter()).any(|r| r.pats.iter().any(|p| matches!(**p, Pat::At(..)))) {
            let rows: Vec<Row> = rows.iter().map(|r| strip_at(r, occs)).collect();
            return self.compile(occs, &rows);
        }
        if self.chain {
            return self.chain(occs, rows);
        }
        let Some(c) = r0.pats.iter().position(|p| !p.is_any()) else {
            return self.leaf(occs, rows);
        };
        if rows.iter().any(|r| matches!(*r.pats[c], Pat::Or(_))) {
            let rows: Vec<Row> = rows.iter().flat_map(|r| expand_or(r, c)).collect();
            return self.compile(occs, &rows);
        }
        let occ = &occs[c];
        let span = r0.pats[c].span().unwrap_or_default();
        match &*r0.pats[c] {
            Pat::Ctor { en, .. } => self.switch(occs, rows, c, en, span),
            Pat::Struct { st, .. } => self.strukt(occs, rows, c, st, span),
            Pat::Array { args, .. } => self.array(occs, rows, c, args.len(), span),
            Pat::Slice { .. } => self.slice(occs, rows, c, span),
            Pat::Int { .. } | Pat::Char { .. } => self.int(occs, rows, c, span),
            Pat::Bool(..) => self.bool(occs, rows, c, span),
            // Byte-string literals among slice patterns are slices of their bytes.
            Pat::Str { bytes: true, .. } if has_slice(rows, c) => self.slice(occs, rows, c, span),
            Pat::Str { bytes, .. } => self.strs(occs, rows, c, *bytes, span),
            Pat::Any(_) | Pat::Or(_) | Pat::At(..) => {
                unreachable!("column chosen for a test at {occ:?}")
            }
        }
    }

    /// The first row's leaf, its cells all `_`: its binders, and if it is guarded the rows
    /// after it, which a false guard falls to.
    fn leaf(&mut self, occs: &[Occ], rows: &[Row]) -> Tree {
        let r0 = &rows[0];
        let binds = row_binds(r0, occs);
        if self.guarded[r0.arm] {
            let rest = Box::new(self.compile(occs, &rows[1..]));
            return Tree::Guard {
                arm: r0.arm,
                binds,
                tests: Vec::new(),
                rest,
            };
        }
        Tree::Leaf { arm: r0.arm, binds }
    }

    /// A chain: the positions some row needs a node at are first taken apart as the tree does
    /// (a struct or an array, which tests nothing, a slice by its length, and a variant some row
    /// binds under, which only a Core W `match` reaches); then each row in turn is
    /// `if <its tests> { its leaf } else { the rows after it }`, up to the first that takes every
    /// value. The last test, whose `else` no value reaches in an exhaustive `match`, is not made
    /// (`Test` with `Fail`).
    fn chain(&mut self, occs: &[Occ], rows: &[Row]) -> Tree {
        let node = (0..occs.len()).find(|&c| rows.iter().any(|r| needs_node(&r.pats[c])));
        if let Some(c) = node {
            if rows.iter().any(|r| matches!(*r.pats[c], Pat::Or(_))) {
                let rows: Vec<Row> = rows.iter().flat_map(|r| expand_or(r, c)).collect();
                return self.compile(occs, &rows);
            }
            let first = (rows.iter().map(|r| r.pats[c].clone()))
                .find(|p| needs_node(p))
                .expect("a cell needing a node");
            let span = first.span().unwrap_or_default();
            return match &*first {
                Pat::Ctor { en, .. } => self.switch(occs, rows, c, en, span),
                Pat::Struct { st, .. } => self.strukt(occs, rows, c, st, span),
                Pat::Array { args, .. } => self.array(occs, rows, c, args.len(), span),
                Pat::Slice { .. } => self.slice(occs, rows, c, span),
                _ => unreachable!("only a variant, a struct, an array or a slice needs a node"),
            };
        }
        let mut kinds = HashMap::new();
        for r in rows {
            for (p, o) in r.pats.iter().zip(occs) {
                self.kind_at(&format!("{o:?}"), p, &mut kinds);
            }
        }
        let mut steps = Vec::new();
        for (i, r) in rows.iter().enumerate() {
            let tests: Vec<(Occ, Rc<Pat>)> = (r.pats.iter().zip(occs))
                .filter(|(p, _)| !p.is_any())
                .map(|(p, o)| (o.clone(), p.clone()))
                .collect();
            let all = tests.is_empty();
            steps.push((i, tests));
            if all && !self.guarded[r.arm] {
                break;
            }
        }
        let mut tree = Tree::Fail;
        for (i, tests) in steps.into_iter().rev() {
            let r = &rows[i];
            let (arm, binds) = (r.arm, row_binds(r, occs));
            tree = match (self.guarded[arm], tests.is_empty()) {
                (true, _) => Tree::Guard {
                    arm,
                    binds,
                    tests,
                    rest: Box::new(tree),
                },
                (false, true) => Tree::Leaf { arm, binds },
                (false, false) => Tree::Test {
                    tests,
                    then: Box::new(Tree::Leaf { arm, binds }),
                    els: Box::new(tree),
                },
            };
        }
        tree
    }

    /// Reports a pattern at `at` (a chain's position, a variant's field named by the variant)
    /// of another kind than the first one there (`kinds`), as a tree's test does.
    fn kind_at(&mut self, at: &str, p: &Pat, kinds: &mut HashMap<String, (String, String)>) {
        let (kind, want) = match p {
            Pat::Any(_) | Pat::At(..) => return,
            Pat::Or(ps) => {
                for q in ps {
                    self.kind_at(at, q, kinds);
                }
                return;
            }
            Pat::Ctor { en, .. } => (format!("enum {en}"), format!("a variant of `{en}`")),
            Pat::Struct { st, written, .. } => (format!("struct {st}"), format!("a `{written}`")),
            Pat::Array { args, .. } => (array_shown(args.len()), array_shown(args.len())),
            Pat::Slice { .. } => ("slice".to_string(), "a slice".to_string()),
            Pat::Int { .. } => ("int".to_string(), "an integer".to_string()),
            Pat::Char { .. } => ("char".to_string(), "a `char`".to_string()),
            Pat::Bool(..) => ("bool".to_string(), "a `Bool`".to_string()),
            Pat::Str { bytes, .. } => {
                (str_shown(*bytes).to_string(), str_shown(*bytes).to_string())
            }
        };
        match kinds.get(at) {
            Some((k, want)) if *k != kind => {
                let want = want.clone();
                return self.mismatch(p, &want);
            }
            Some(_) => {}
            None => {
                kinds.insert(at.to_string(), (kind, want));
            }
        }
        match p {
            Pat::Ctor { variant, args, .. } => {
                for (i, a) in args.iter().enumerate() {
                    self.kind_at(&format!("{at}/{variant}.{i}"), a, kinds);
                }
            }
            Pat::Struct { args, .. } => {
                for (i, a) in args.iter().enumerate() {
                    self.kind_at(&format!("{at}/{i}"), a, kinds);
                }
            }
            _ => {}
        }
    }

    /// Whether `r` matches every value and no guard can refuse it.
    fn takes_all(&self, r: &Row) -> bool {
        r.all_any() && !self.guarded[r.arm]
    }

    /// Reports a row whose pattern at the tested column is of another kind, and drops it.
    fn mismatch(&mut self, p: &Pat, want: &str) {
        let span = p.span().unwrap_or_default();
        let got = match p {
            Pat::Ctor { en, .. } => format!("a variant of `{en}`"),
            Pat::Struct { written, .. } => format!("a `{written}`"),
            Pat::Array { args, .. } => array_shown(args.len()),
            Pat::Slice { .. } => "a slice".to_string(),
            Pat::Int { .. } => "an integer".to_string(),
            Pat::Char { .. } => "a `char`".to_string(),
            Pat::Bool(..) => "a `Bool`".to_string(),
            Pat::Str { bytes, .. } => str_shown(*bytes).to_string(),
            Pat::Any(_) | Pat::Or(_) | Pat::At(..) => return,
        };
        self.errors.push((
            SRule::Type,
            span,
            format!("{got} pattern where {want} is matched"),
        ));
    }

    /// Whether a binder in `r` makes the test of `occ` matter to the subtree: by value, a
    /// binding of `occ` or of what contains it rebuilds `occ` from the variant and its fields.
    /// Under a struct this holds only if the struct is taken apart, which the emitter decides;
    /// one read in place ignores the `Rebuild` fields.
    fn rebuilds(&self, r: &Row, occ: &Occ) -> bool {
        self.by_value && r.binds().any(|b| is_prefix(&b.occ, occ))
    }

    /// The locals of the `arity` fields at columns `c..` that `srows` reach, and whether the
    /// subtree is the same whatever variant was tested: it reads no field and rebuilds nothing.
    fn fields(&self, srows: &[Row], c: usize, arity: usize, occ: &Occ) -> (Vec<Field>, bool) {
        let leaf = srows.first().filter(|r| self.takes_all(r));
        let rebuilt = match leaf {
            Some(r0) => self.rebuilds(r0, occ),
            None => srows.iter().any(|r| self.rebuilds(r, occ)),
        };
        let fields: Vec<Field> = (0..arity)
            .map(|i| match leaf {
                Some(r0) => match &*r0.pats[c + i] {
                    Pat::Any(Some(b)) => Field::User(b.clone()),
                    _ if rebuilt => Field::Rebuild,
                    _ => Field::Wild,
                },
                None if srows
                    .iter()
                    .any(|r| !matches!(*r.pats[c + i], Pat::Any(None))) =>
                {
                    Field::Fresh(srows.iter().find_map(|r| match &*r.pats[c + i] {
                        Pat::Any(Some(b)) => Some(b.name.clone()),
                        _ => None,
                    }))
                }
                None if rebuilt => Field::Rebuild,
                None => Field::Wild,
            })
            .collect();
        let shared = !rebuilt && fields.iter().all(|f| *f == Field::Wild);
        (fields, shared)
    }

    /// A Core W `match` on the enum at column `c`. Rows are split among the variants in one
    /// pass; the variants whose remaining rows are the same matrix and read no field (every
    /// variant no row names, unless a binder there rebuilds the tested value) share one arm and
    /// one subtree, so the default rows are compiled once per test, not once per variant.
    fn switch(&mut self, occs: &[Occ], rows: &[Row], c: usize, en: &str, span: Span) -> Tree {
        let occ = &occs[c];
        for r in rows {
            match &*r.pats[c] {
                Pat::Ctor { en: e, .. } if e == en => {}
                p => self.mismatch(p, &format!("a variant of `{en}`")),
            }
        }
        let variants = &self.enums[en];
        let index: HashMap<&str, usize> = (variants.iter().enumerate())
            .map(|(i, (v, _))| (v.as_str(), i))
            .collect();
        // The rows of each variant some row names (with the span first naming it), and the
        // others' rows: the wild ones with column `c` removed.
        let mut named: Vec<Option<(Span, Vec<Row>)>> = vec![None; variants.len()];
        for r in rows {
            if let Pat::Ctor {
                en: e,
                variant,
                span: s,
                ..
            } = &*r.pats[c]
                && e == en
            {
                named[index[variant.as_str()]].get_or_insert((*s, Vec::new()));
            }
        }
        let mut default = Vec::new();
        for r in rows {
            match &*r.pats[c] {
                Pat::Ctor {
                    en: e,
                    variant,
                    args,
                    ..
                } if e == en => {
                    let (_, srows) = named[index[variant.as_str()]].as_mut().expect("named");
                    srows.push(replace(r, c, args, occ));
                }
                Pat::Any(_) => {
                    for (slot, (_, arity)) in named.iter_mut().zip(variants) {
                        if let Some((_, srows)) = slot {
                            srows.push(replace(r, c, &vec![self.wild.clone(); *arity], occ));
                        }
                    }
                    default.push(replace(r, c, &[], occ));
                }
                _ => {}
            }
        }
        let (_, default_shared) = self.fields(&default, 0, 0, occ);
        let default = self.reached_rows(default);
        let mut rest = occs.to_vec();
        rest.remove(c);
        let mut cases: Vec<Case> = Vec::new();
        // The case each shared matrix (its rows without the fields' columns) went to.
        let mut shared: HashMap<Vec<Row>, usize> = HashMap::new();
        let mut default_case = None;
        for ((variant, arity), slot) in variants.iter().zip(named) {
            let arity = *arity;
            // `Ok`: the variant's subtree is that of a shared matrix (`None`: the default rows);
            // `Err`: its own rows.
            let (vspan, own) = match slot {
                Some((s, srows)) => match self.fields(&srows, c, arity, occ) {
                    (_, true) => (s, Ok(Some(self.reached_rows(without(srows, c, arity))))),
                    (fields, false) => (s, Err((srows, fields))),
                },
                None if default_shared => (span, Ok(None)),
                None => {
                    let fill = vec![self.wild.clone(); arity];
                    let srows: Vec<Row> = (rows.iter())
                        .filter(|r| r.pats[c].is_any())
                        .map(|r| replace(r, c, &fill, occ))
                        .collect();
                    let (fields, _) = self.fields(&srows, c, arity, occ);
                    (span, Err((srows, fields)))
                }
            };
            let alt = |fields| Alt {
                variant: variant.clone(),
                span: vspan,
                fields,
            };
            let (srows, fields) = match own {
                Ok(matrix) => {
                    let known = match &matrix {
                        None => default_case,
                        Some(m) => shared.get(m).copied(),
                    };
                    let k = match known {
                        Some(k) => k,
                        None => {
                            let matrix = matrix.unwrap_or_else(|| default.clone());
                            let then = self.compile(&rest, &matrix);
                            if matrix == default {
                                default_case = Some(cases.len());
                            }
                            shared.insert(matrix, cases.len());
                            cases.push(Case {
                                alts: Vec::new(),
                                then,
                            });
                            cases.len() - 1
                        }
                    };
                    cases[k].alts.push(alt(vec![Field::Wild; arity]));
                    continue;
                }
                Err(own) => own,
            };
            let mut new_occs = occs[..c].to_vec();
            new_occs.extend((0..arity).map(|i| {
                let mut o = occ.clone();
                o.push(i as u32);
                o
            }));
            new_occs.extend_from_slice(&occs[c + 1..]);
            let then = self.compile(&new_occs, &srows);
            cases.push(Case {
                alts: vec![alt(fields)],
                then,
            });
        }
        Tree::Switch {
            occ: occ.clone(),
            en: en.to_string(),
            span,
            cases,
        }
    }

    /// The struct at column `c`, which the first row naming it names: no test, its column
    /// replaced by one per field (`_` in a row that matches the whole struct, whose binder binds
    /// it whole).
    fn strukt(&mut self, occs: &[Occ], rows: &[Row], c: usize, st: &str, span: Span) -> Tree {
        let occ = &occs[c];
        let mut named = rows.iter().map(|r| &*r.pats[c]);
        let Some(Pat::Struct {
            written, fields, ..
        }) = named.find(|p| matches!(p, Pat::Struct { .. }))
        else {
            unreachable!("a column some row tests with a struct pattern")
        };
        let (written, fields) = (written.clone(), fields.clone());
        let fill = vec![self.wild.clone(); fields.len()];
        let mut srows = Vec::with_capacity(rows.len());
        for r in rows {
            match &*r.pats[c] {
                Pat::Struct { st: s, args, .. } if s == st => srows.push(replace(r, c, args, occ)),
                Pat::Any(_) => srows.push(replace(r, c, &fill, occ)),
                p => self.mismatch(p, &format!("a `{written}`")),
            }
        }
        let mut new_occs = occs[..c].to_vec();
        new_occs.extend((0..fields.len()).map(|i| {
            let mut o = occ.clone();
            o.push(i as u32);
            o
        }));
        new_occs.extend_from_slice(&occs[c + 1..]);
        let then = self.compile(&new_occs, &srows);
        Tree::Struct {
            occ: occ.clone(),
            st: st.to_string(),
            written,
            span,
            then: Box::new(then),
        }
    }

    /// The array of `len` elements at column `c`: no test, its column replaced by one per
    /// element (`_` in a row that matches it whole). A row's array pattern of another length
    /// is `S-Type`.
    fn array(&mut self, occs: &[Occ], rows: &[Row], c: usize, len: usize, span: Span) -> Tree {
        let occ = &occs[c];
        let fill = vec![self.wild.clone(); len];
        let mut srows = Vec::with_capacity(rows.len());
        for r in rows {
            match &*r.pats[c] {
                Pat::Array { args, .. } if args.len() == len => {
                    srows.push(replace(r, c, args, occ));
                }
                Pat::Any(_) => srows.push(replace(r, c, &fill, occ)),
                p => self.mismatch(p, &array_shown(len)),
            }
        }
        let mut new_occs = occs[..c].to_vec();
        new_occs.extend((0..len).map(|i| {
            let mut o = occ.clone();
            o.push(i as u32);
            o
        }));
        new_occs.extend_from_slice(&occs[c + 1..]);
        let then = self.compile(&new_occs, &srows);
        Tree::Array {
            occ: occ.clone(),
            len,
            span,
            then: Box::new(then),
        }
    }

    /// The slice at column `c` (a byte-string literal there the slice of its bytes) by its
    /// length (`split_lengths`): each class holds the rows holding its lengths, the column
    /// replaced by the class's elements and a rest binder bound to its view; the lengths no
    /// class holds go to the rows with `_` there, the column removed.
    fn slice(&mut self, occs: &[Occ], rows: &[Row], c: usize, span: Span) -> Tree {
        let occ = &occs[c];
        let mut byte = |b: u8, s: Span| Rc::new(byte_pat(b, s));
        let mut kept: Vec<(&Row, Option<SliceCell>)> = Vec::with_capacity(rows.len());
        for r in rows {
            match &*r.pats[c] {
                Pat::Any(_) => kept.push((r, None)),
                p => match slice_cell(p, &mut byte) {
                    Some(cell) => kept.push((r, Some(cell))),
                    None => self.mismatch(p, "a slice"),
                },
            }
        }
        let cells: Vec<&SliceCell> = kept.iter().filter_map(|(_, cell)| cell.as_ref()).collect();
        let split = split_lengths(&cells);
        let class = |this: &mut Self, len: SliceLen| {
            // Past the limit, `compile` answers `Fail` at once: the class's rows, as many cells
            // as its arity a row, are not made (a segment `..[n]` writes `n` in a few bytes).
            if this.work > this.limit {
                return Tree::Fail;
            }
            let mut srows = Vec::new();
            for (r, cell) in &kept {
                let row = match cell {
                    None => replace(r, c, &vec![this.wild.clone(); len.arity()], occ),
                    Some(cell) => {
                        let Some(elems) = cell.at(len, &this.wild) else {
                            continue;
                        };
                        let mut row = replace(r, c, &elems, occ);
                        for (name, step) in cell.view_binds() {
                            let mut at = occ.clone();
                            at.push(step);
                            row.binds = Some(Rc::new(Binds {
                                name,
                                occ: at,
                                rest: row.binds.take(),
                            }));
                        }
                        row
                    }
                };
                srows.push(row);
            }
            let mut new_occs = occs[..c].to_vec();
            new_occs.extend(len.steps().map(|s| {
                let mut o = occ.clone();
                o.push(s);
                o
            }));
            new_occs.extend_from_slice(&occs[c + 1..]);
            this.compile(&new_occs, &srows)
        };
        let cases = (split.exact.iter())
            .map(|&n| (n, class(self, SliceLen::Exactly(n))))
            .collect();
        let var = split.var.map(|len| (len, Box::new(class(self, len))));
        let default = split.gap.map(|_| {
            let drows: Vec<Row> = (kept.iter())
                .filter(|(_, cell)| cell.is_none())
                .map(|(r, _)| replace(r, c, &[], occ))
                .collect();
            let mut rest = occs.to_vec();
            rest.remove(c);
            Box::new(self.compile(&rest, &drows))
        });
        Tree::Slice {
            occ: occ.clone(),
            span,
            cases,
            var,
            default,
        }
    }

    /// A test of the integer or `char` (as the first row's pattern is) at column `c`: the
    /// type's values cut at every row's interval ends into segments, each a case holding the
    /// rows whose interval contains it (adjacent ones with the same rows merged); the values no
    /// interval holds are the default's, when there are any.
    fn int(&mut self, occs: &[Occ], rows: &[Row], c: usize, span: Span) -> Tree {
        let occ = &occs[c];
        let chars = matches!(*rows[0].pats[c], Pat::Char { .. });
        let mut dom: Option<Vec<(i128, i128)>> = chars.then(|| CHAR_DOM.to_vec());
        let mut name = "char";
        // Each kept row with its interval, `None` for `_` or a binder; rows of the other kind
        // are reported and dropped.
        let mut kept: Vec<(&Row, Option<Interval>)> = Vec::new();
        for r in rows {
            let iv = match (&*r.pats[c], chars) {
                (
                    Pat::Int {
                        lo,
                        hi,
                        suf,
                        dom: d,
                        span,
                    },
                    false,
                ) => {
                    if dom.is_none()
                        && let Some((l, h, n)) = *d
                    {
                        dom = Some(vec![(l, h)]);
                        name = n;
                    }
                    Some((*lo, *hi, *suf, *span))
                }
                (Pat::Char { lo, hi, span }, true) => Some((*lo, *hi, None, *span)),
                (Pat::Any(_), _) => None,
                (p, _) => {
                    self.mismatch(p, if chars { "a `char`" } else { "an integer" });
                    continue;
                }
            };
            kept.push((r, iv));
        }
        let known = dom.is_some();
        // A type not known yet: wide enough for any literal, its default always kept.
        let dom = dom.unwrap_or_else(|| vec![(-(1i128 << 64), 1i128 << 64)]);
        let mut cuts: Vec<i128> = dom.iter().flat_map(|&(l, h)| [l, h + 1]).collect();
        cuts.extend(
            kept.iter()
                .filter_map(|k| k.1)
                .flat_map(|(l, h, ..)| [l, h + 1]),
        );
        cuts.sort_unstable();
        cuts.dedup();
        let seg_of = |v: i128| cuts.partition_point(|&x| x <= v) - 1;
        let nseg = cuts.len() - 1;
        // The first row whose interval holds each segment, then each segment's rows in order.
        let mut first: Vec<Option<FirstRow>> = vec![None; nseg];
        for (i, (_, iv)) in kept.iter().enumerate() {
            if let Some((l, h, suf, s)) = *iv {
                for f in &mut first[seg_of(l)..=seg_of(h)] {
                    f.get_or_insert((i, suf, s));
                }
            }
        }
        let mut seg_rows: Vec<Vec<Row>> = vec![Vec::new(); nseg];
        let mut drows = Vec::new();
        for (r, iv) in &kept {
            let row = replace(r, c, &[], occ);
            let segs = match iv {
                Some((l, h, ..)) => seg_of(*l)..seg_of(*h) + 1,
                None => 0..nseg,
            };
            for k in segs.filter(|k| first[*k].is_some()) {
                seg_rows[k].push(row.clone());
            }
            if iv.is_none() {
                drows.push(row);
            }
        }
        let in_dom = |v: i128| dom.iter().any(|&(l, h)| l <= v && v <= h);
        let mut segs: Vec<(i128, i128, FirstRow, Vec<Row>)> = Vec::new();
        let mut gap = None;
        for k in (0..nseg).filter(|k| in_dom(cuts[*k])) {
            let (lo, hi) = (cuts[k], cuts[k + 1] - 1);
            let Some(f) = first[k] else {
                gap.get_or_insert(lo);
                continue;
            };
            let srows = std::mem::take(&mut seg_rows[k]);
            if let Some(last) = segs.last_mut()
                && last.1 + 1 == lo
                && last.3 == srows
            {
                last.1 = hi;
                last.2.0 = last.2.0.min(f.0);
                continue;
            }
            segs.push((lo, hi, f, srows));
        }
        segs.sort_by_key(|s| (s.2.0, s.0));
        let mut rest = occs.to_vec();
        rest.remove(c);
        let cases: Vec<IntCase> = (segs.into_iter())
            .map(|(lo, hi, (_, suf, span), srows)| IntCase {
                lo,
                hi,
                suf,
                span,
                then: self.compile(&rest, &srows),
            })
            .collect();
        let before = self.work;
        let default = gap.is_some().then(|| Box::new(self.compile(&rest, &drows)));
        // Each chain of the search ends in the default.
        self.work += (self.work - before) * (int_chains(cases.len()) - 1);
        Tree::Int {
            occ: occ.clone(),
            span,
            chars,
            bounds: known.then(|| (dom[0].0, dom[dom.len() - 1].1, name)),
            cases,
            default,
        }
    }

    /// `if occ { … } else { … }`, or no test when both branches have the same rows.
    fn bool(&mut self, occs: &[Occ], rows: &[Row], c: usize, span: Span) -> Tree {
        let occ = &occs[c];
        for r in rows {
            if !matches!(*r.pats[c], Pat::Bool(..) | Pat::Any(_)) {
                self.mismatch(&r.pats[c], "a `Bool`");
            }
        }
        let mut rest = occs.to_vec();
        rest.remove(c);
        let branch = |b: bool| -> Vec<Row> {
            (rows.iter())
                .filter(|r| match *r.pats[c] {
                    Pat::Any(_) => true,
                    Pat::Bool(x, _) => x == b,
                    _ => false,
                })
                .map(|r| replace(r, c, &[], occ))
                .collect()
        };
        let (t_rows, f_rows) = (branch(true), branch(false));
        if t_rows == f_rows {
            return self.compile(&rest, &t_rows);
        }
        let t = Box::new(self.compile(&rest, &t_rows));
        let f = Box::new(self.compile(&rest, &f_rows));
        Tree::Bool {
            occ: occ.clone(),
            span,
            t,
            f,
        }
    }

    /// A test of the string (byte string when `bytes`) at column `c`: one case per distinct
    /// literal, in order of the first row naming it, holding the rows with that literal or `_`
    /// there; the rows with `_` are the default's. A row with a pattern of another kind there
    /// is reported and dropped; more than `MAX_STR_CASES` literals are S-Match, too large.
    fn strs(&mut self, occs: &[Occ], rows: &[Row], c: usize, bytes: bool, span: Span) -> Tree {
        let occ = &occs[c];
        // Each literal with the span first naming it and its rows, then the default's rows.
        let mut lits: Vec<(Rc<[u8]>, Span, Vec<Row>)> = Vec::new();
        let mut index: HashMap<Rc<[u8]>, usize> = HashMap::new();
        let mut drows: Vec<Row> = Vec::new();
        for r in rows {
            match &*r.pats[c] {
                Pat::Str {
                    value,
                    bytes: b,
                    span: s,
                } if *b == bytes => {
                    let k = *index.entry(value.clone()).or_insert_with(|| {
                        // A literal's rows start with the `_` rows before it.
                        lits.push((value.clone(), *s, drows.clone()));
                        lits.len() - 1
                    });
                    lits[k].2.push(replace(r, c, &[], occ));
                }
                Pat::Any(_) => {
                    let row = replace(r, c, &[], occ);
                    for (_, _, srows) in &mut lits {
                        srows.push(row.clone());
                    }
                    drows.push(row);
                }
                p => self.mismatch(p, str_shown(bytes)),
            }
        }
        if lits.len() > MAX_STR_CASES {
            let kind = if bytes { "byte-string" } else { "string" };
            let msg = format!(
                "`match` too large: one position tests {} distinct {kind} literals, one nested \
                 `else if` each, more than the {MAX_STR_CASES} a chain may nest; split it into \
                 nested `match`es, or test the length or a prefix first",
                lits.len()
            );
            // A position under several variants is tested once in each: one report.
            if !self.errors.iter().any(|e| e.1 == span && e.2 == msg) {
                self.errors.push((SRule::Match, span, msg));
            }
            return Tree::Fail;
        }
        let mut rest = occs.to_vec();
        rest.remove(c);
        let cases = (lits.into_iter())
            .map(|(value, span, srows)| StrCase {
                value,
                span,
                then: self.compile(&rest, &srows),
            })
            .collect();
        let default = Box::new(self.compile(&rest, &drows));
        Tree::Str {
            occ: occ.clone(),
            span,
            bytes,
            cases,
            default,
        }
    }
}

/// `rows` without the `arity` columns at `c` (fields no row reads).
fn without(mut rows: Vec<Row>, c: usize, arity: usize) -> Vec<Row> {
    for r in &mut rows {
        r.pats.drain(c..c + arity);
    }
    rows
}

impl Compiler<'_> {
    /// The rows of `rows` a value can reach: past a row that takes everything, none.
    fn reached_rows(&self, mut rows: Vec<Row>) -> Vec<Row> {
        if let Some(i) = rows.iter().position(|r| self.takes_all(r)) {
            rows.truncate(i + 1);
        }
        rows
    }
}

/// `row` once per alternative of its or-pattern at column `c` (nested ones flattened).
fn expand_or(row: &Row, c: usize) -> Vec<Row> {
    let mut ps = Vec::new();
    alternatives(&row.pats[c], &mut ps);
    ps.into_iter()
        .map(|p| {
            let mut r = row.clone();
            r.pats[c] = p;
            r
        })
        .collect()
}

/// The alternatives of `p`, nested or-patterns flattened (`p` itself if it is none).
fn alternatives(p: &Rc<Pat>, out: &mut Vec<Rc<Pat>>) {
    match &**p {
        Pat::Or(ps) => ps.iter().for_each(|q| alternatives(q, out)),
        _ => out.push(p.clone()),
    }
}

/// What `row`'s leaf binds: its binders so far, earliest first, then those of its cells.
fn row_binds(row: &Row, occs: &[Occ]) -> Vec<(Ident, Occ)> {
    let mut binds: Vec<(Ident, Occ)> = (row.binds())
        .map(|b| (b.name.clone(), b.occ.clone()))
        .collect();
    binds.reverse();
    for (p, o) in row.pats.iter().zip(occs) {
        if let Pat::Any(Some(b)) = &**p {
            binds.push((b.clone(), o.clone()));
        }
    }
    binds
}

/// Whether `p` binds nothing and reads no array or slice element: a test a chain makes through
/// a shared borrow of its position (`Tree::Test`).
fn pure(p: &Pat) -> bool {
    match p {
        Pat::Any(b) => b.is_none(),
        Pat::At(..) | Pat::Array { .. } | Pat::Slice { .. } => false,
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Or(args) => {
            args.iter().all(|a| pure(a))
        }
        Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => true,
    }
}

/// Whether a chain takes `p`'s position apart as the tree does: a struct or an array, which
/// tests nothing, a slice, by its length, or a pattern that binds under a variant (`pure`'s
/// converse).
fn needs_node(p: &Pat) -> bool {
    match p {
        Pat::Struct { .. } | Pat::Array { .. } | Pat::Slice { .. } => true,
        Pat::Ctor { .. } | Pat::Or(_) => !pure(p),
        Pat::Any(_)
        | Pat::At(..)
        | Pat::Int { .. }
        | Pat::Char { .. }
        | Pat::Bool(..)
        | Pat::Str { .. } => false,
    }
}

/// Whether a row's cell at column `c` is a slice pattern: the column is a slice's, its
/// byte-string literals slices of their bytes.
fn has_slice(rows: &[Row], c: usize) -> bool {
    rows.iter().any(|r| matches!(*r.pats[c], Pat::Slice { .. }))
}

/// Whether `t` tests or binds an occurrence strictly under `occ`.
pub(super) fn reads_below(t: &Tree, occ: &Occ) -> bool {
    reads(t, &|o: &Occ| o.len() > occ.len() && is_prefix(occ, o), true)
}

/// Whether `t` tests or binds `occ` or an occurrence under it; a struct or an array there,
/// which tests nothing, reads what its subtree reads.
pub(super) fn reads_at(t: &Tree, occ: &Occ) -> bool {
    reads(t, &|o: &Occ| is_prefix(occ, o), false)
}

/// Whether `t` tests or binds an occurrence `hit` holds of, a struct or an array at one
/// counting when `shapes`.
fn reads(t: &Tree, hit: &dyn Fn(&Occ) -> bool, shapes: bool) -> bool {
    any_occ(t, &mut |o, seen| match seen {
        Seen::Shape { .. } => shapes && hit(o),
        Seen::Bind | Seen::Test => hit(o),
    })
}

/// The steps right under `occ` to the occurrences `t` names, ascending: what a slice's subtree
/// reads of it, element by element, and the rests it binds; with `binders` false, only what it
/// tests or takes apart, not what binders alone read.
pub(super) fn steps_below(t: &Tree, occ: &Occ, binders: bool) -> BTreeSet<u32> {
    let mut steps = BTreeSet::new();
    any_occ(t, &mut |o, seen| {
        let named = binders || !matches!(seen, Seen::Bind);
        if named && o.len() > occ.len() && is_prefix(occ, o) {
            steps.insert(o[occ.len()]);
        }
        false
    });
    steps
}

/// A byte test may read a value, but a binder at that same position must borrow the slot.
pub(super) fn binds_at(t: &Tree, occ: &Occ) -> bool {
    any_occ(t, &mut |o, seen| matches!(seen, Seen::Bind) && o == occ)
}

/// Whether `t` binds an occurrence strictly under `occ`: a part of what `occ` holds.
pub(super) fn binds_under(t: &Tree, occ: &Occ) -> bool {
    any_occ(t, &mut |o, seen| {
        matches!(seen, Seen::Bind) && o.len() > occ.len() && is_prefix(occ, o)
    })
}

/// Whether `t` binds an occurrence strictly under `occ` where a guard has run: a guarded arm's
/// binder (bound once its guard holds) or one of the rows a failed guard falls through to.
pub(super) fn binds_past_guard(t: &Tree, occ: &Occ) -> bool {
    let below = |o: &Occ| o.len() > occ.len() && is_prefix(occ, o);
    match t {
        Tree::Leaf { .. } | Tree::Fail => false,
        Tree::Guard { binds, rest, .. } => {
            binds.iter().any(|(_, o)| below(o)) || binds_under(rest, occ)
        }
        Tree::Test { then, els, .. } => binds_past_guard(then, occ) || binds_past_guard(els, occ),
        Tree::Switch { cases, .. } => cases.iter().any(|c| binds_past_guard(&c.then, occ)),
        Tree::Int { cases, default, .. } => {
            cases.iter().any(|c| binds_past_guard(&c.then, occ))
                || default.iter().any(|d| binds_past_guard(d, occ))
        }
        Tree::Bool { t, f, .. } => binds_past_guard(t, occ) || binds_past_guard(f, occ),
        Tree::Str { cases, default, .. } => {
            cases.iter().any(|c| binds_past_guard(&c.then, occ)) || binds_past_guard(default, occ)
        }
        Tree::Slice {
            cases,
            var,
            default,
            ..
        } => {
            cases.iter().any(|(_, c)| binds_past_guard(c, occ))
                || var.iter().any(|(_, v)| binds_past_guard(v, occ))
                || default.iter().any(|d| binds_past_guard(d, occ))
        }
        Tree::Struct { then, .. } | Tree::Array { then, .. } => binds_past_guard(then, occ),
    }
}

/// Whether every binder strictly under `occ` is reached from it through struct fields alone
/// (`(a, _)`, `P { x, .. }`), so a borrow of `occ` projects to it: no occurrence from `occ`
/// down that a binder lies under is a variant, a slice or an array.
pub(super) fn binds_through_fields(t: &Tree, occ: &Occ) -> bool {
    !any_occ(t, &mut |o, seen| match seen {
        Seen::Shape { fields: true } | Seen::Bind => false,
        Seen::Shape { fields: false } | Seen::Test => is_prefix(occ, o) && binds_under(t, o),
    })
}

/// How a tree names an occurrence.
enum Seen {
    /// A binder binds it.
    Bind,
    /// A test reads it, or a node tests it.
    Test,
    /// A struct (`fields`) or an array node takes it apart, testing nothing.
    Shape { fields: bool },
}

/// Whether `f` holds of an occurrence `t` names, visited in the tree's order.
fn any_occ<'t>(t: &'t Tree, f: &mut dyn FnMut(&'t Occ, Seen) -> bool) -> bool {
    let binds = |bs: &'t [(Ident, Occ)], f: &mut dyn FnMut(&'t Occ, Seen) -> bool| {
        bs.iter().any(|(_, o)| f(o, Seen::Bind))
    };
    let tests = |ts: &'t [(Occ, Rc<Pat>)], f: &mut dyn FnMut(&'t Occ, Seen) -> bool| {
        ts.iter().any(|(o, _)| f(o, Seen::Test))
    };
    match t {
        Tree::Leaf { binds: bs, .. } => binds(bs, f),
        Tree::Guard {
            binds: bs,
            tests: ts,
            rest,
            ..
        } => binds(bs, f) || tests(ts, f) || any_occ(rest, f),
        Tree::Test {
            tests: ts,
            then,
            els,
        } => tests(ts, f) || any_occ(then, f) || any_occ(els, f),
        Tree::Switch { occ, cases, .. } => {
            f(occ, Seen::Test) || cases.iter().any(|c| any_occ(&c.then, f))
        }
        Tree::Int {
            occ,
            cases,
            default,
            ..
        } => {
            f(occ, Seen::Test)
                || cases.iter().any(|c| any_occ(&c.then, f))
                || default.iter().any(|d| any_occ(d, f))
        }
        Tree::Bool { occ, t, f: e, .. } => f(occ, Seen::Test) || any_occ(t, f) || any_occ(e, f),
        Tree::Str {
            occ,
            cases,
            default,
            ..
        } => f(occ, Seen::Test) || cases.iter().any(|c| any_occ(&c.then, f)) || any_occ(default, f),
        Tree::Slice {
            occ,
            cases,
            var,
            default,
            ..
        } => {
            f(occ, Seen::Test)
                || cases.iter().any(|(_, c)| any_occ(c, f))
                || var.iter().any(|(_, v)| any_occ(v, f))
                || default.iter().any(|d| any_occ(d, f))
        }
        Tree::Struct { occ, then, .. } => f(occ, Seen::Shape { fields: true }) || any_occ(then, f),
        Tree::Array { occ, then, .. } => f(occ, Seen::Shape { fields: false }) || any_occ(then, f),
        Tree::Fail => false,
    }
}
