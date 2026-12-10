//! Patterns (surface.md §5 "Patterns"): resolution of a `match`'s patterns and their
//! compilation into a decision tree over flat Core W `match`es and integer, `char`, `Bool` and
//! string equality tests; a tree that would grow past `exact_budget` is compiled as a chain of
//! each arm's tests instead (`Tree::Test`), linear in the arms. Coverage (`coverage`) is judged
//! apart from both.
//! Pure: the tree names occurrences by their path from the scrutinee and decides what each
//! test binds; `expr.rs` emits it.

mod coverage;

pub(super) use coverage::{MAX_COVERAGE, coverage};

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use super::super::SRule;
use super::super::ast::{self, Ident};
use super::env::{Env, first_index, subst_for};
use super::ity::{ITy, subst_ty_to_ity};
use crate::surface::nav::Target;
use crate::syntax::{IntTy, Len, MAX_NESTING, Span, encode_bytes, encode_char, encode_str};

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
    /// when it has one), then `suffix`.
    Slice {
        span: Span,
        prefix: Vec<Rc<Pat>>,
        rest: Option<Option<Ident>>,
        suffix: Vec<Rc<Pat>>,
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

/// The values of integer type `t`.
fn int_bounds(t: &ITy) -> Option<IntDom> {
    match t {
        ITy::Int => Some((i128::from(i64::MIN), i128::from(i64::MAX), "Int")),
        ITy::Fixed(it) => Some((it.min_val(), it.max_val(), it.name())),
        _ => None,
    }
}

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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SliceStep {
    /// Element `i` from the start.
    Elem(u32),
    /// Element `len - j`, `j ≥ 1`.
    FromEnd(u32),
    /// The view of the elements after the first `k` and before the last `m`.
    Rest(u32, u32),
}

const FROM_END: u32 = 2 << 30;
const REST: u32 = 3 << 30;

/// The most elements a slice pattern writes on one side of its rest: `SliceStep::Rest` holds
/// both counts in one step.
pub(super) const MAX_SIDE: usize = (1 << 15) - 1;

impl SliceStep {
    pub(super) fn code(self) -> u32 {
        match self {
            SliceStep::Elem(i) => i,
            SliceStep::FromEnd(j) => FROM_END | j,
            SliceStep::Rest(k, m) => REST | k << 15 | m,
        }
    }

    pub(super) fn of(code: u32) -> SliceStep {
        match code >> 30 {
            3 => SliceStep::Rest((code >> 15) & MAX_SIDE as u32, code & MAX_SIDE as u32),
            2 => SliceStep::FromEnd(code & !FROM_END),
            _ => SliceStep::Elem(code),
        }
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
            ..
        } => Some(SliceCell {
            prefix: prefix.clone(),
            rest: rest.clone(),
            suffix: suffix.clone(),
        }),
        Pat::Str {
            value,
            bytes: true,
            span,
        } => Some(SliceCell {
            prefix: value.iter().map(|b| byte(*b, *span)).collect(),
            rest: None,
            suffix: Vec::new(),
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

    /// The rest's binder, if it has one, and the step to the view it binds.
    pub(super) fn rest_bind(&self) -> Option<(Ident, u32)> {
        let b = self.rest.clone()??;
        let (k, m) = (self.prefix.len() as u32, self.suffix.len() as u32);
        Some((b, SliceStep::Rest(k, m).code()))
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

/// Resolves one arm's pattern; reports through `env` (S-Name) and `errors`. `self_head` is
/// the Core W name of the type `Self` names, in an `impl`. `ty` is the scrutinee's type when an arm
/// writes a variant no name in scope is (`needs_type`): a variant `V` or `E::V` of the enum it
/// is then resolves by it (decision 4295).
pub(super) fn resolve(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let pat = resolve_inner(env, p, self_head, ty, errors);
    let mut seen = HashSet::new();
    check_binders(&pat, &mut seen, errors);
    pat
}

/// Whether `p` writes a variant `V` or `E::V` that no name in scope resolves, a bare prelude or
/// built-in name some enum also declares a variant of (`shadowed_variant`'s hint), an integer
/// pattern, whose coverage the type's values bound, or an array pattern, which is a slice's
/// at a view, so the scrutinee's type may (`resolve`).
pub(super) fn needs_type(env: &Env, p: &ast::Pattern) -> bool {
    match p {
        ast::Pattern::Variant { path, args, .. } => {
            !env.peek_variant_path(path)
                || matches!(path.as_slice(), [v] if env.scope.names_shadowed_builtin(&v.name))
                || args.iter().flatten().any(|a| needs_type(env, a))
        }
        ast::Pattern::Struct { fields, .. } => fields.iter().any(|(_, a)| needs_type(env, a)),
        // `()` checks it stands at `()` (decision 9440).
        ast::Pattern::Tuple(parts, _) if parts.is_empty() => true,
        ast::Pattern::Tuple(parts, _) => parts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::Array(..) | ast::Pattern::Reflect { binder: None, .. } => true,
        ast::Pattern::Or(alts, _) => alts.iter().any(|a| needs_type(env, a)),
        ast::Pattern::At(_, p, _) => needs_type(env, p),
        ast::Pattern::Int(..) | ast::Pattern::Range { .. } => true,
        _ => false,
    }
}

/// An integer literal pattern's interval at `ty` (its suffix's, when it has one): `S-Type`
/// when the type is known and `v` lies outside it.
fn int_pat(
    (lo, hi): (i128, i128),
    suf: Option<IntTy>,
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let t = suf
        .map(ITy::Fixed)
        .or_else(|| ty.map(|t| strip_borrows(t).clone()));
    let dom = t.as_ref().and_then(int_bounds);
    if let (Some((min, max, _)), Some(t)) = (dom, &t)
        && let Some(v) = [lo, hi].into_iter().find(|v| !(min..=max).contains(v))
    {
        let msg = format!("integer literal `{v}` is out of range for `{t}` ({min}..={max})");
        errors.push((SRule::Type, span, msg));
        return Pat::Any(None);
    }
    Pat::Int {
        lo,
        hi,
        suf,
        dom,
        span,
    }
}

/// `lo..=hi` or `lo..hi`, both integers or both `char`s, or open at one end (`lo..`, `..=hi`,
/// `..hi`), which is then the type's bound: `S-Type` otherwise, and `S-Match` when no value lies
/// in it.
fn range_pat(
    (lo, hi, inclusive): (Option<&ast::Pattern>, Option<&ast::Pattern>, bool),
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let last = |v: i128| if inclusive { v } else { v - 1 };
    let dots = if inclusive { "..=" } else { ".." };
    let int = |p: &ast::Pattern| match p {
        ast::Pattern::Int(v, suf, _) => Some((*v, *suf)),
        _ => None,
    };
    let chr = |p: &ast::Pattern| match p {
        ast::Pattern::Char(c, _) => Some(i128::from(u32::from(*c))),
        _ => None,
    };
    let ends = || lo.into_iter().chain(hi);
    // The interval, whether it holds integers (and their suffix), and the range as written.
    let (int_suf, (a, b), written) = if ends().all(|p| int(p).is_some()) {
        let suf = ends().find_map(|p| int(p)?.1);
        let dom = (suf
            .map(ITy::Fixed)
            .or_else(|| ty.map(|t| strip_borrows(t).clone())))
        .as_ref()
        .and_then(int_bounds);
        let ab = match (lo.and_then(int), hi.and_then(int), dom) {
            (Some((a, _)), Some((b, _)), _) => (a, last(b)),
            (Some((a, _)), None, Some((_, max, _))) => (a, max),
            (None, Some((b, _)), Some((min, _, _))) => (min, last(b)),
            _ => {
                let msg = "an open range pattern ends at its type's bound, and the matched \
                           integer type is not known here: annotate it";
                errors.push((SRule::Type, span, msg.to_string()));
                return Pat::Any(None);
            }
        };
        let text =
            |p: Option<&ast::Pattern>| p.and_then(int).map_or(String::new(), |e| e.0.to_string());
        (Some(suf), ab, format!("{}{dots}{}", text(lo), text(hi)))
    } else if ends().all(|p| chr(p).is_some()) {
        let a = lo.and_then(chr).unwrap_or(0);
        let b = hi
            .and_then(chr)
            .map_or(i128::from(u32::from(char::MAX)), last);
        let show = |p: Option<&ast::Pattern>| {
            let c = p
                .and_then(chr)
                .and_then(|v| char::from_u32(u32::try_from(v).ok()?));
            c.map_or(String::new(), |c| format!("'{}'", encode_char(c)))
        };
        (None, (a, b), format!("{}{dots}{}", show(lo), show(hi)))
    } else {
        let msg = "a range pattern's ends are both integers or both `char`s";
        errors.push((SRule::Type, span, msg.to_string()));
        return Pat::Any(None);
    };
    if a > b {
        errors.push((
            SRule::Match,
            span,
            format!("range `{written}` matches no value"),
        ));
        return Pat::Any(None);
    }
    match int_suf {
        Some(suf) => int_pat((a, b), suf, span, ty, errors),
        None => Pat::Char { lo: a, hi: b, span },
    }
}

fn resolve_inner(
    env: &mut Env,
    p: &ast::Pattern,
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    match p {
        ast::Pattern::Wildcard(_) => Pat::Any(None),
        ast::Pattern::Binder(id) => Pat::Any(Some(id.clone())),
        ast::Pattern::Int(v, suf, span) => int_pat((*v, *v), *suf, *span, ty, errors),
        ast::Pattern::Range {
            lo,
            hi,
            inclusive,
            span,
        } => range_pat(
            (lo.as_deref(), hi.as_deref(), *inclusive),
            *span,
            ty,
            errors,
        ),
        ast::Pattern::At(b, p, _) => Pat::At(
            b.clone(),
            Rc::new(resolve_inner(env, p, self_head, ty, errors)),
        ),
        ast::Pattern::Char(c, span) => {
            let v = i128::from(u32::from(*c));
            Pat::Char {
                lo: v,
                hi: v,
                span: *span,
            }
        }
        ast::Pattern::Bool(b, span) => Pat::Bool(*b, *span),
        ast::Pattern::Str(s, span) => Pat::Str {
            value: s.as_bytes().into(),
            bytes: false,
            span: *span,
        },
        ast::Pattern::ByteStr(b, span) => Pat::Str {
            value: b.as_slice().into(),
            bytes: true,
            span: *span,
        },
        ast::Pattern::Or(alts, _) => Pat::Or(
            (alts.iter())
                .map(|a| Rc::new(resolve_inner(env, a, self_head, ty, errors)))
                .collect(),
        ),
        // `[v]` where `v` is no variant binder (`lower_match` took those): an array's.
        ast::Pattern::Reflect {
            variant,
            binder: None,
            span,
        } => {
            let parts = [ast::Pattern::Binder(variant.clone())];
            array_pat(env, (&parts, *span), self_head, ty, errors)
        }
        ast::Pattern::Reflect { span, .. } => {
            let msg = "a `[v](p)` pattern is a whole arm: `match &x { [v](p) => …, _ => … }`";
            errors.push((SRule::Match, *span, msg.to_string()));
            Pat::Any(None)
        }
        ast::Pattern::Array(parts, span) => array_pat(env, (parts, *span), self_head, ty, errors),
        ast::Pattern::Rest(..) => {
            unreachable!("the parser makes a rest an array pattern's element")
        }
        // `()`: the one value of `()`, so it tests nothing (decision 9275); against a known
        // type other than `()` it is S-Type (decision 9440).
        ast::Pattern::Tuple(parts, span) if parts.is_empty() => {
            if let Some(t) = ty.map(strip_borrows)
                && !matches!(t, ITy::Unit | ITy::Var(_) | ITy::Error | ITy::Never)
            {
                let msg = format!("the pattern `()` matches a value of type `()`, not `{t}`");
                errors.push((SRule::Type, *span, msg));
            }
            Pat::Any(None)
        }
        // `(p, q)`: the struct pattern `Tuple2 { _0: p, _1: q }` (decision 4486).
        ast::Pattern::Tuple(parts, span) => {
            let Some(core) = super::ty::tuple_core(env, parts.len(), *span) else {
                return Pat::Any(None);
            };
            let fields = (parts.iter().enumerate())
                .map(|(i, p)| {
                    // A component names no field in the text, so navigation there reaches its
                    // binder, not `TupleN._i`.
                    let at = p.span();
                    let name = ast::Ident {
                        name: format!("_{i}"),
                        span: Span { hi: at.lo, ..at },
                    };
                    (name, p.clone())
                })
                .collect();
            let st = ast::Pattern::Struct {
                path: vec![ast::Ident {
                    name: core.to_string(),
                    span: *span,
                }],
                fields,
                rest: false,
                span: *span,
            };
            match resolve_inner(env, &st, self_head, ty, errors) {
                Pat::Struct {
                    st,
                    span,
                    fields,
                    args,
                    ..
                } => Pat::Struct {
                    st,
                    written: format!("({})", vec!["_"; parts.len()].join(", ")),
                    span,
                    fields,
                    args,
                },
                other => other,
            }
        }
        ast::Pattern::Variant { path, args, span } => {
            let written = written(path);
            let reported = env.report.mark();
            // `Self::V` is a variant of the enum `Self` names, as `E::V` written out is.
            let self_variant = match (path.as_slice(), self_head) {
                ([s, v], Some(head)) if s.name == "Self" => env.type_variant(head, v),
                _ => None,
            };
            let resolved = self_variant
                .or_else(|| env.resolve_variant_path(path))
                .or_else(|| {
                    env.report
                        .clean_since(reported)
                        .then(|| env.variant_of_type(path, ty?))
                        .flatten()
                });
            // `None =>` where the scrutinee's enum has its own `None` (surface.md §11).
            if let [id] = path.as_slice()
                && resolved.as_ref().is_none_or(|(_, v)| *v == id.name)
                && let Some(e) = ty.and_then(|t| env.shadowed_variant(id, t))
            {
                env.report.push(e);
                return Pat::Any(None);
            }
            let Some((en, variant)) = resolved else {
                if env.report.clean_since(reported) {
                    let msg = format!("unknown variant `{written}`{}", env.variant_hint(path));
                    errors.push((SRule::Name, *span, msg));
                }
                return Pat::Any(None);
            };
            let decl = &(env.decls.enum_decl(&en).expect("declared"));
            let fields: Vec<_> = (env
                .decls
                .variant_index(&en, &variant)
                .map(|i| &decl.variants[i]))
            .map_or(&[][..], |v| &v.fields[..])
            .iter()
            .map(|(t, _)| t)
            .collect();
            let arity = fields.len();
            // Each field's type at the scrutinee's instance, for the variants inside.
            let field_tys: Vec<ITy> = match ty.map(strip_borrows) {
                Some(ITy::Named(n, _, targs)) if *n == en => {
                    let sub = subst_for(&decl.tparams, targs);
                    (fields.iter()).map(|t| subst_ty_to_ity(t, &sub)).collect()
                }
                _ => Vec::new(),
            };
            let args: Vec<Rc<Pat>> = (args.iter().flatten().enumerate())
                .map(|(i, a)| Rc::new(resolve_inner(env, a, self_head, field_tys.get(i), errors)))
                .collect();
            if args.len() != arity {
                let msg = format!(
                    "variant `{written}` has {arity} field{}; the pattern gives {}",
                    if arity == 1 { "" } else { "s" },
                    args.len()
                );
                errors.push((SRule::Match, *span, msg));
                return Pat::Any(None);
            }
            Pat::Ctor {
                en,
                variant,
                span: *span,
                args,
            }
        }
        ast::Pattern::Struct {
            path,
            fields,
            rest,
            span,
        } => {
            let written = written(path);
            let reported = env.report.mark();
            let st = match (path.as_slice(), self_head) {
                ([one], Some(s)) if one.name == "Self" => Some(s.to_string()),
                _ => env.resolve_item_path(path).map(|id| id.name),
            };
            let Some(decl) = st.as_ref().and_then(|s| env.decls.struct_decl(s)).cloned() else {
                if env.report.clean_since(reported) {
                    errors.push((SRule::Name, *span, format!("unknown struct `{written}`")));
                }
                return Pat::Any(None);
            };
            let st = st.expect("resolved");
            let mut args: Vec<Option<Rc<Pat>>> = vec![None; decl.fields.len()];
            // Each field's type at the scrutinee's instance, for the variants inside.
            let sub = match ty.map(strip_borrows) {
                Some(ITy::Named(n, _, targs)) if *n == st => Some(subst_for(&decl.tparams, targs)),
                _ => None,
            };
            let field_ix = first_index(&decl.fields, |f| &f.name);
            for (name, p) in fields {
                let at = field_ix.get(name.name.as_str()).copied();
                let field_ty = sub.as_ref().and_then(|sub| {
                    let f = &decl.fields[at?];
                    Some(subst_ty_to_ity(&f.ty, sub))
                });
                let pat = Rc::new(resolve_inner(env, p, self_head, field_ty.as_ref(), errors));
                match at {
                    Some(i) if args[i].is_none() => {
                        let target = Target::Field(st.clone(), name.name.clone());
                        env.nav.record_use(name.span, target);
                        env.check_field_vis(&st, &name.name, name.span);
                        args[i] = Some(pat);
                    }
                    Some(_) => {
                        let msg = format!("field `{}` is named twice in one pattern", name.name);
                        errors.push((SRule::Match, name.span, msg));
                    }
                    None => {
                        let msg = format!("struct `{written}` has no field `{}`", name.name);
                        errors.push((SRule::Name, name.span, msg));
                    }
                }
            }
            // Outside its module a struct's private fields are matched only by `..` (§11).
            let hidden = (env.scope.hidden_fields(&st, span.file))
                .map(|v| (v.private.clone(), env.scope.module_display(v.file)));
            let unnamed = |private: bool| -> Vec<String> {
                (decl.fields.iter().zip(&args))
                    .filter(|(f, a)| {
                        a.is_none()
                            && private == hidden.as_ref().is_some_and(|(h, _)| h.contains(&f.name))
                    })
                    .map(|(f, _)| format!("`{}`", f.name))
                    .collect()
            };
            let (unnamed, unnamed_private) = (unnamed(false), unnamed(true));
            let plural = |n: usize| if n == 1 { "" } else { "s" };
            if !rest && let Some((_, module)) = hidden.filter(|_| !unnamed_private.is_empty()) {
                let msg = format!(
                    "pattern `{written} {{ … }}` must end with `..`: field{} {} of `{written}` \
                     {} private to module `{module}`",
                    plural(unnamed_private.len()),
                    unnamed_private.join(", "),
                    if unnamed_private.len() == 1 {
                        "is"
                    } else {
                        "are"
                    },
                );
                errors.push((SRule::Match, *span, msg));
            } else if !rest && !unnamed.is_empty() {
                let msg = format!(
                    "pattern `{written} {{ … }}` does not name field{} {}: name {} or end the \
                     pattern with `..`",
                    plural(unnamed.len()),
                    unnamed.join(", "),
                    if unnamed.len() == 1 { "it" } else { "them" },
                );
                errors.push((SRule::Match, *span, msg));
            }
            let wild = Rc::new(Pat::Any(None));
            Pat::Struct {
                st,
                written,
                span: *span,
                fields: decl.fields.iter().map(|f| f.name.clone()).collect(),
                args: (args.into_iter())
                    .map(|a| a.unwrap_or_else(|| wild.clone()))
                    .collect(),
            }
        }
    }
}

/// `[p, …]` at a position of type `ty`: an array pattern at an array (a rest standing for the
/// elements the length leaves, as Rust's does), a slice pattern at a view (`&[T]`, `&[u8]`)
/// or with a rest where the type is not known; `S-Match` for two rests, a rest binder over an
/// array (not in this version) and a side of a rest past `MAX_SIDE`, `S-Type` for more
/// elements than the array has.
fn array_pat(
    env: &mut Env,
    (parts, span): (&[ast::Pattern], Span),
    self_head: Option<&str>,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    let rests: Vec<usize> = (parts.iter().enumerate())
        .filter(|(_, p)| matches!(p, ast::Pattern::Rest(..)))
        .map(|(i, _)| i)
        .collect();
    if let [_, second, ..] = rests.as_slice() {
        let msg = "a slice pattern has one `..` at most: `[first, .., last]`";
        errors.push((SRule::Match, parts[*second].span(), msg.to_string()));
        return Pat::Any(None);
    }
    let byte = ITy::Fixed(IntTy::U8);
    let shape = ty.map(strip_borrows);
    let elem = match shape {
        Some(ITy::Array(_, t) | ITy::Slice(_, t)) => Some(&**t),
        Some(ITy::Bytes(None)) => Some(&byte),
        _ => None,
    };
    let mut resolved = |ps: &[ast::Pattern]| -> Vec<Rc<Pat>> {
        (ps.iter())
            .map(|p| Rc::new(resolve_inner(env, p, self_head, elem, errors)))
            .collect()
    };
    let view = matches!(shape, Some(ITy::Slice(..) | ITy::Bytes(None)));
    let Some(&at) = rests.first() else {
        let args = resolved(parts);
        return match view {
            true => Pat::Slice {
                span,
                prefix: args,
                rest: None,
                suffix: Vec::new(),
            },
            false => Pat::Array { span, args },
        };
    };
    let ast::Pattern::Rest(binder, rest_span) = &parts[at] else {
        unreachable!("a rest")
    };
    let (prefix, suffix) = (resolved(&parts[..at]), resolved(&parts[at + 1..]));
    let written = prefix.len() + suffix.len();
    match shape {
        Some(ITy::Array(Len::Lit(n), _)) => {
            let n = *n as usize;
            if written > n {
                let msg = format!(
                    "a pattern of at least {written} elements where an array of {n} is matched"
                );
                errors.push((SRule::Type, span, msg));
                return Pat::Any(None);
            }
            if let Some(b) = binder {
                let msg = format!(
                    "a rest binder `{} @ ..` over an array is not supported in this version: \
                     match a view of the array, `match &arr[..] {{ [a, {} @ ..] => … }}`, where \
                     it binds a slice",
                    b.name, b.name
                );
                errors.push((SRule::Match, *rest_span, msg));
                return Pat::Any(None);
            }
            let mut args = prefix;
            args.extend(std::iter::repeat_n(Rc::new(Pat::Any(None)), n - written));
            args.extend(suffix);
            Pat::Array { span, args }
        }
        _ if prefix.len().max(suffix.len()) > MAX_SIDE => {
            let msg = format!(
                "a slice pattern writes at most {MAX_SIDE} elements on each side of its `..`"
            );
            errors.push((SRule::Match, span, msg));
            Pat::Any(None)
        }
        _ => Pat::Slice {
            span,
            prefix,
            rest: Some(binder.clone()),
            suffix,
        },
    }
}

/// An array pattern's kind, as a message names it: "a `[_; 3]`".
fn array_shown(len: usize) -> String {
    format!("a `[_; {len}]`")
}

/// A path as the source writes it.
fn written(path: &[Ident]) -> String {
    (path.iter())
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

/// `ty` through every borrow.
fn strip_borrows(mut ty: &ITy) -> &ITy {
    while let ITy::Borrow(_, inner, _) = ty {
        ty = inner;
    }
    ty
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
        Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => false,
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
            args.iter().any(|a| binds(a))
        }
        Pat::Slice { prefix, suffix, .. } => prefix.iter().chain(suffix).any(|a| binds(a)),
        Pat::Or(alts) => alts.iter().any(|a| binds(a)),
    }
}

/// The binders of `p`; reports a name bound twice in one alternative and alternatives that
/// bind different names.
fn check_binders(p: &Pat, seen: &mut HashSet<String>, errors: &mut Vec<PatError>) {
    fn bind(b: &Ident, seen: &mut HashSet<String>, errors: &mut Vec<PatError>) {
        if !seen.insert(b.name.clone()) {
            errors.push((
                SRule::Match,
                b.span,
                format!("`{}` is bound twice in one pattern", b.name),
            ));
        }
    }
    match p {
        Pat::Any(Some(b)) => bind(b, seen, errors),
        Pat::At(b, p) => {
            bind(b, seen, errors);
            check_binders(p, seen, errors);
        }
        Pat::Any(None) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => {}
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
            for a in args {
                check_binders(a, seen, errors);
            }
        }
        Pat::Slice {
            prefix,
            rest,
            suffix,
            ..
        } => {
            for a in prefix {
                check_binders(a, seen, errors);
            }
            if let Some(Some(b)) = rest {
                bind(b, seen, errors);
            }
            for a in suffix {
                check_binders(a, seen, errors);
            }
        }
        Pat::Or(alts) => {
            let before = seen.clone();
            let mut first: Option<HashSet<String>> = None;
            for a in alts {
                let mut s = before.clone();
                check_binders(a, &mut s, errors);
                match &first {
                    None => first = Some(s),
                    Some(f) if *f != s => {
                        let missing = f
                            .symmetric_difference(&s)
                            .min()
                            .cloned()
                            .unwrap_or_default();
                        let span = a.span().unwrap_or(Span::default());
                        errors.push((
                            SRule::Match,
                            span,
                            format!("`{missing}` is not bound in every alternative"),
                        ));
                    }
                    Some(_) => {}
                }
            }
            if let Some(f) = first {
                *seen = f;
            }
        }
    }
}

/// The variants of each enum a pattern names, in declaration order, with their arities.
pub(super) type Enums = HashMap<String, Vec<(String, usize)>>;

pub(super) fn enums_of(env: &Env, pats: &[Pat]) -> Enums {
    fn walk(env: &Env, p: &Pat, out: &mut Enums) {
        match p {
            Pat::Ctor { en, args, .. } => {
                if !out.contains_key(en) {
                    let variants = ((env.decls.enum_decl(en).expect("declared")).variants.iter())
                        .map(|v| (v.name.clone(), v.fields.len()))
                        .collect();
                    out.insert(en.clone(), variants);
                }
                for a in args {
                    walk(env, a, out);
                }
            }
            Pat::Or(ps) => ps.iter().for_each(|a| walk(env, a, out)),
            Pat::Struct { args, .. } | Pat::Array { args, .. } => {
                args.iter().for_each(|a| walk(env, a, out))
            }
            Pat::Slice { prefix, suffix, .. } => {
                prefix.iter().chain(suffix).for_each(|a| walk(env, a, out))
            }
            Pat::At(_, a) => walk(env, a, out),
            Pat::Any(_) | Pat::Int { .. } | Pat::Char { .. } | Pat::Bool(..) | Pat::Str { .. } => {}
        }
    }
    let mut out = Enums::new();
    for p in pats {
        walk(env, p, &mut out);
    }
    out
}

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
            let mut srows = Vec::new();
            for (r, cell) in &kept {
                let row = match cell {
                    None => replace(r, c, &vec![this.wild.clone(); len.arity()], occ),
                    Some(cell) => {
                        let Some(elems) = cell.at(len, &this.wild) else {
                            continue;
                        };
                        let mut row = replace(r, c, &elems, occ);
                        if let Some((name, step)) = cell.rest_bind() {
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
        Seen::Bind(_) | Seen::Test => hit(o),
    })
}

/// The steps right under `occ` to the occurrences `t` names, ascending: what a slice's subtree
/// reads of it, element by element, and the rests it binds; with `binders` false, only what it
/// tests or takes apart, not what binders alone read.
pub(super) fn steps_below(t: &Tree, occ: &Occ, binders: bool) -> BTreeSet<u32> {
    let mut steps = BTreeSet::new();
    any_occ(t, &mut |o, seen| {
        let named = binders || !matches!(seen, Seen::Bind(_));
        if named && o.len() > occ.len() && is_prefix(occ, o) {
            steps.insert(o[occ.len()]);
        }
        false
    });
    steps
}

/// Whether `t` binds an occurrence strictly under `occ`: a part of what `occ` holds.
pub(super) fn binds_under(t: &Tree, occ: &Occ) -> bool {
    any_occ(t, &mut |o, seen| {
        matches!(seen, Seen::Bind(_)) && o.len() > occ.len() && is_prefix(occ, o)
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
        Seen::Shape { fields: true } | Seen::Bind(_) => false,
        Seen::Shape { fields: false } | Seen::Test => is_prefix(occ, o) && binds_under(t, o),
    })
}

/// The binders `t` binds to the occurrences right under `occ` that `step` holds of, each
/// once, in the order `t` meets them.
pub(super) fn binders_below(t: &Tree, occ: &Occ, step: &dyn Fn(u32) -> bool) -> Vec<Ident> {
    let mut out: Vec<Ident> = Vec::new();
    any_occ(t, &mut |o, seen| {
        if let Seen::Bind(b) = seen
            && o.len() == occ.len() + 1
            && is_prefix(occ, o)
            && step(o[occ.len()])
            && !out.contains(b)
        {
            out.push(b.clone());
        }
        false
    });
    out
}

/// How a tree names an occurrence.
enum Seen<'t> {
    /// A binder binds it.
    Bind(&'t Ident),
    /// A test reads it, or a node tests it.
    Test,
    /// A struct (`fields`) or an array node takes it apart, testing nothing.
    Shape { fields: bool },
}

/// Whether `f` holds of an occurrence `t` names, visited in the tree's order.
fn any_occ<'t>(t: &'t Tree, f: &mut dyn FnMut(&'t Occ, Seen<'t>) -> bool) -> bool {
    let binds = |bs: &'t [(Ident, Occ)], f: &mut dyn FnMut(&'t Occ, Seen<'t>) -> bool| {
        bs.iter().any(|(b, o)| f(o, Seen::Bind(b)))
    };
    let tests = |ts: &'t [(Occ, Rc<Pat>)], f: &mut dyn FnMut(&'t Occ, Seen<'t>) -> bool| {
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
