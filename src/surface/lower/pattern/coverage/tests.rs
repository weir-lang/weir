//! `coverage` against a reference that enumerates the scrutinee's values: random matrices over
//! small finite types (`Bool`, enums and `Option`, structs and arrays of them, integer and `char`
//! positions with literals and ranges, string and byte-string positions with literals, slices of
//! small scalars and byte views with slice patterns (a rest, bound or not, among the elements)
//! and byte-string literals, `_`, binders, `@` and or-patterns, nested to depth 3), each arm's
//! reachability, exhaustiveness and the named value compared. A slice is enumerated up to one
//! element past the longest pattern at it, as every longer length behaves alike. The same
//! matrices, compiled as a decision tree and as a chain, pick each value's arm as the reference
//! does.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::rc::Rc;

use super::super::resolve::array_pat;
use super::super::{
    CHAR_DOM, Compiler, Enums, MAX_SEGMENTS, MAX_SIDE, MAX_WORK, Occ, Pat, Row, SliceStep, Tree,
    U8_DOM, compile, exact_budget, str_written,
};
use super::{Row as CovRow, Search, coverage, erase};
use crate::surface::lower::env::Env;
use crate::surface::read::ast::{self, Ident};
use crate::syntax::{Program, Span};

/// SplitMix64: deterministic from its seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// True `pct` times in a hundred.
    fn pct(&mut self, pct: usize) -> bool {
        self.below(100) < pct
    }

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

#[derive(Clone, Debug)]
enum Ty {
    Bool,
    /// An index into `Univ::enums`.
    Enum(usize),
    /// An index into `Univ::structs`.
    Struct(usize),
    Array(Rc<Ty>, usize),
    Int(i128, i128, &'static str),
    Char,
    /// `Str`, or `&[u8]` when `true`.
    Str(bool),
    /// A slice view of its elements' type: of bytes (`&[u8]`, its elements `Byte`) when `true`.
    Slice(Rc<Ty>, bool),
    /// A byte view's element.
    Byte,
}

/// An enum's variants: each one's name and field types.
type Variants = Vec<(String, Vec<Ty>)>;

/// The types a matrix's scrutinee is built of.
#[derive(Default)]
struct Univ {
    /// Each enum's name and variants.
    enums: Vec<(String, Variants)>,
    /// Each struct's name and field types.
    structs: Vec<(String, Vec<Ty>)>,
}

const INTS: [(i128, i128, &str); 3] = [
    (0, 255, "u8"),
    (-128, 127, "i8"),
    (i64::MIN as i128, i64::MAX as i128, "Int"),
];

/// The values an integer pattern bounds are drawn from, by type.
fn int_pool(name: &str) -> &'static [i128] {
    match name {
        "u8" => &[0, 1, 2, 3, 5, 254, 255],
        "i8" => &[-128, -127, -1, 0, 1, 2, 126, 127],
        _ => &[
            i64::MIN as i128,
            i64::MIN as i128 + 1,
            -1,
            0,
            1,
            2,
            3,
            i64::MAX as i128,
        ],
    }
}

/// The scalar values a `char` pattern's bounds are drawn from: letters and the domain's edges.
const CHAR_POOL: [i128; 9] = [0, 0x61, 0x62, 0x63, 0x64, 0x65, 0xD7FF, 0xE000, 0x10FFFF];

/// The literals a string pattern is drawn from; the reference tries each and `STR_OTHER`.
const STR_POOL: [&str; 4] = ["", "a", "b", "ab"];

/// A string no pattern names.
const STR_OTHER: &str = "zz";

/// The bytes a byte view's element pattern is drawn from.
const BYTE_POOL: [i128; 2] = [b'a' as i128, b'b' as i128];

/// The literals a byte-string pattern at a byte view is drawn from.
const BYTES_POOL: [&str; 5] = ["", "a", "b", "ab", "ba"];

impl Univ {
    fn gen_ty(&mut self, rng: &mut Rng, depth: usize) -> Ty {
        let leaf = depth == 0;
        match rng.below(if leaf { 8 } else { 12 }) {
            0 => Ty::Bool,
            1 => {
                let (l, h, n) = rng.pick(&INTS);
                Ty::Int(l, h, n)
            }
            2 => Ty::Char,
            3 => Ty::Str(rng.pct(50)),
            4 | 5 => self.gen_enum(rng, depth),
            6 => {
                let t = self.gen_scalar(rng);
                Ty::Slice(Rc::new(t), false)
            }
            7 => Ty::Slice(Rc::new(Ty::Byte), true),
            8 => {
                let t = self.gen_ty(rng, depth - 1);
                let i = self.enums.len();
                let some = vec![("None".to_string(), vec![]), ("Some".to_string(), vec![t])];
                self.enums.push(("Option".to_string(), some));
                Ty::Enum(i)
            }
            9 | 10 => {
                let n = 1 + rng.below(3);
                let fields = (0..n).map(|_| self.gen_ty(rng, depth - 1)).collect();
                let i = self.structs.len();
                self.structs.push((format!("S{i}"), fields));
                Ty::Struct(i)
            }
            _ => Ty::Array(Rc::new(self.gen_ty(rng, depth - 1)), rng.below(3)),
        }
    }

    /// A slice's element type: a `Bool` or an enum of fieldless variants, few values each.
    fn gen_scalar(&mut self, rng: &mut Rng) -> Ty {
        match rng.pct(40) {
            true => Ty::Bool,
            false => self.gen_enum(rng, 0),
        }
    }

    /// An enum of 1 to 4 variants of 0 to 2 fields each (none at a leaf), the fields of depth
    /// `depth - 1`.
    fn gen_enum(&mut self, rng: &mut Rng, depth: usize) -> Ty {
        let i = self.enums.len();
        let name = format!("E{i}");
        self.enums.push((name.clone(), Vec::new()));
        let n = 1 + rng.below(4);
        let variants = (0..n)
            .map(|v| {
                let arity = if depth == 0 { 0 } else { rng.below(3) };
                let fields = (0..arity).map(|_| self.gen_ty(rng, depth - 1)).collect();
                (format!("{name}V{v}"), fields)
            })
            .collect();
        self.enums[i].1 = variants;
        Ty::Enum(i)
    }

    fn enums(&self) -> Enums {
        (self.enums.iter())
            .map(|(en, vs)| {
                let vs = vs.iter().map(|(v, fs)| (v.clone(), fs.len())).collect();
                (en.clone(), vs)
            })
            .collect()
    }

    fn gen_pat(&self, rng: &mut Rng, ty: &Ty, top: bool) -> Pat {
        // Per hundred: `_` or a binder, an or-pattern, `@`; fewer at the top, where one
        // takes every value left.
        let (wild, or, at) = if top { (2, 10, 13) } else { (30, 38, 41) };
        let r = rng.below(100);
        if r < wild {
            return match rng.pct(30) {
                true => Pat::Any(Some(ident("x"))),
                false => Pat::Any(None),
            };
        }
        if r < or {
            let n = 2 + rng.below(2);
            return Pat::Or(
                (0..n)
                    .map(|_| Rc::new(self.gen_pat(rng, ty, top)))
                    .collect(),
            );
        }
        if r < at {
            return Pat::At(ident("y"), Rc::new(self.gen_pat(rng, ty, top)));
        }
        let span = Span::default();
        match ty {
            Ty::Bool => Pat::Bool(rng.pct(50), span),
            Ty::Enum(i) => {
                let (en, vs) = &self.enums[*i];
                let (variant, fields) = &vs[rng.below(vs.len())];
                let args = (fields.iter())
                    .map(|t| Rc::new(self.gen_pat(rng, t, false)))
                    .collect();
                Pat::Ctor {
                    en: en.clone(),
                    variant: variant.clone(),
                    span,
                    args,
                }
            }
            Ty::Struct(i) => {
                let (st, fields) = &self.structs[*i];
                // `..` stands for the fields left out: each `_`.
                let dots = rng.pct(40);
                let args = (fields.iter())
                    .map(|t| match dots && rng.pct(50) {
                        true => Rc::new(Pat::Any(None)),
                        false => Rc::new(self.gen_pat(rng, t, false)),
                    })
                    .collect();
                Pat::Struct {
                    st: st.clone(),
                    written: st.clone(),
                    span,
                    fields: (0..fields.len()).map(|f| format!("f{f}")).collect(),
                    args,
                }
            }
            Ty::Array(t, n) => Pat::Array {
                span,
                args: (0..*n)
                    .map(|_| Rc::new(self.gen_pat(rng, t, false)))
                    .collect(),
            },
            Ty::Int(l, h, name) => {
                let (lo, hi) = bounds(rng, int_pool(name));
                Pat::Int {
                    lo,
                    hi,
                    suf: None,
                    dom: Some((*l, *h, name)),
                    span,
                }
            }
            Ty::Char => {
                let (lo, hi) = bounds(rng, &CHAR_POOL);
                Pat::Char { lo, hi, span }
            }
            Ty::Str(bytes) => Pat::Str {
                value: rng.pick(&STR_POOL).as_bytes().into(),
                bytes: *bytes,
                span,
            },
            Ty::Slice(_, true) if rng.pct(30) => Pat::Str {
                value: rng.pick(&BYTES_POOL).as_bytes().into(),
                bytes: true,
                span,
            },
            Ty::Slice(t, _) => {
                let elems = |rng: &mut Rng, n: usize| -> Vec<Rc<Pat>> {
                    (0..n)
                        .map(|_| Rc::new(self.gen_pat(rng, t, false)))
                        .collect()
                };
                let n = rng.below(3);
                let prefix = elems(rng, n);
                let rest = rng.pct(60).then(|| rng.pct(30).then(|| ident("r")));
                let suffix = match rest {
                    Some(_) => {
                        let n = rng.below(2);
                        elems(rng, n)
                    }
                    None => Vec::new(),
                };
                Pat::Slice {
                    span,
                    prefix,
                    rest,
                    suffix,
                    parts: Vec::new(),
                }
            }
            Ty::Byte => {
                let (lo, hi) = bounds(rng, &BYTE_POOL);
                Pat::Int {
                    lo,
                    hi,
                    suf: None,
                    dom: Some(U8_DOM),
                    span,
                }
            }
        }
    }
}

fn ident(name: &str) -> Ident {
    Ident {
        name: name.to_string(),
        span: Span::default(),
    }
}

/// A literal (half the time) or a range from `pool`.
fn bounds(rng: &mut Rng, pool: &[i128]) -> (i128, i128) {
    let a = rng.pick(pool);
    match rng.pct(50) {
        true => (a, a),
        false => {
            let b = rng.pick(pool);
            (a.min(b), a.max(b))
        }
    }
}

#[derive(Clone, Debug)]
enum Val {
    Bool(bool),
    Variant(String, Vec<Val>),
    /// A struct's fields or an array's elements.
    Tuple(Vec<Val>),
    /// An integer, or a `char`'s scalar value.
    Int(i128),
    /// A string's bytes.
    Str(Rc<[u8]>),
    /// A slice's elements.
    Seq(Vec<Val>),
}

/// The values of each integer type, and of `char` (under `"char"`), the reference tries: each
/// segment the patterns' bounds cut the domain into, by its least value and the one before it,
/// and the domain's ends.
type Reps = HashMap<&'static str, BTreeSet<i128>>;

fn reps_of(pats: &[Pat]) -> Reps {
    fn add(out: &mut Reps, name: &'static str, dom: &[(i128, i128)], lo: i128, hi: i128) {
        let set = out.entry(name).or_default();
        let in_dom = |v: i128| dom.iter().any(|&(l, h)| l <= v && v <= h);
        for &(l, h) in dom {
            set.extend([l, h, h + 1]);
        }
        set.extend([lo - 1, lo, hi, hi + 1]);
        set.retain(|&v| in_dom(v));
    }
    fn walk(p: &Pat, out: &mut Reps, bytes: bool) {
        match p {
            Pat::Int {
                lo,
                hi,
                dom: Some((l, h, name)),
                ..
            } => add(
                out,
                if bytes { "byte" } else { name },
                &[(*l, *h)],
                *lo,
                *hi,
            ),
            Pat::Char { lo, hi, .. } => add(out, "char", &CHAR_DOM, *lo, *hi),
            Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
                args.iter().for_each(|a| walk(a, out, false))
            }
            // A slice's elements are bytes when an element pattern is an integer: no other
            // slice has integer elements.
            Pat::Slice { prefix, suffix, .. } => {
                let len = (prefix.len() + suffix.len()) as i128;
                out.entry("len").or_default().insert(len);
                prefix.iter().chain(suffix).for_each(|a| walk(a, out, true))
            }
            Pat::Str {
                value, bytes: true, ..
            } => {
                out.entry("len").or_default().insert(value.len() as i128);
                for b in value.iter() {
                    add(out, "byte", &[(0, 255)], i128::from(*b), i128::from(*b));
                }
            }
            Pat::Or(ps) => ps.iter().for_each(|a| walk(a, out, bytes)),
            Pat::At(_, a) => walk(a, out, bytes),
            Pat::Any(_) | Pat::Bool(..) | Pat::Int { .. } | Pat::Str { .. } => {}
        }
    }
    let mut out = Reps::new();
    pats.iter().for_each(|p| walk(p, &mut out, false));
    out
}

/// The values the reference tries, at most `cap` (`None` past it).
fn values(u: &Univ, ty: &Ty, reps: &Reps, cap: usize) -> Option<Vec<Val>> {
    let product = |tys: &[Ty]| -> Option<Vec<Vec<Val>>> {
        let mut out = vec![Vec::new()];
        for t in tys {
            let vs = values(u, t, reps, cap)?;
            if out.len() * vs.len() > cap {
                return None;
            }
            out = (out.iter())
                .flat_map(|o| {
                    vs.iter().map(move |v| {
                        let mut o = o.clone();
                        o.push(v.clone());
                        o
                    })
                })
                .collect();
        }
        Some(out)
    };
    let scalar = |name: &str, dom: &[(i128, i128)]| -> Vec<Val> {
        let ends = || {
            dom.iter()
                .flat_map(|&(l, h)| [l, h])
                .collect::<BTreeSet<_>>()
        };
        let set = reps.get(name).cloned().unwrap_or_else(ends);
        set.into_iter().map(Val::Int).collect()
    };
    let vs = match ty {
        Ty::Bool => vec![Val::Bool(true), Val::Bool(false)],
        Ty::Enum(i) => {
            let mut out = Vec::new();
            for (v, fields) in &u.enums[*i].1 {
                let fs = product(fields)?;
                out.extend(fs.into_iter().map(|f| Val::Variant(v.clone(), f)));
            }
            out
        }
        Ty::Struct(i) => (product(&u.structs[*i].1)?.into_iter())
            .map(Val::Tuple)
            .collect(),
        Ty::Array(t, n) => (product(&vec![(**t).clone(); *n])?.into_iter())
            .map(Val::Tuple)
            .collect(),
        Ty::Int(l, h, name) => scalar(name, &[(*l, *h)]),
        Ty::Byte => scalar("byte", &[(0, 255)]),
        Ty::Char => scalar("char", &CHAR_DOM),
        Ty::Str(_) => (STR_POOL.iter().chain([&STR_OTHER]))
            .map(|s| Val::Str(s.as_bytes().into()))
            .collect(),
        // Every length up to one past the longest pattern, each element any value.
        Ty::Slice(t, _) => {
            let longest = reps.get("len").and_then(|l| l.last().copied()).unwrap_or(0);
            let mut out = Vec::new();
            for n in 0..=longest as usize + 1 {
                out.extend(product(&vec![(**t).clone(); n])?.into_iter().map(Val::Seq));
                if out.len() > cap {
                    return None;
                }
            }
            out
        }
    };
    (vs.len() <= cap).then_some(vs)
}

fn matches(p: &Pat, v: &Val) -> bool {
    match (p, v) {
        (Pat::Any(_), _) => true,
        (Pat::At(_, q), v) => matches(q, v),
        (Pat::Or(ps), v) => ps.iter().any(|q| matches(q, v)),
        (Pat::Bool(b, _), Val::Bool(x)) => b == x,
        (Pat::Ctor { variant, args, .. }, Val::Variant(w, fs)) => {
            variant == w && args.iter().zip(fs).all(|(a, f)| matches(a, f))
        }
        (Pat::Struct { args, .. } | Pat::Array { args, .. }, Val::Tuple(fs)) => {
            args.iter().zip(fs).all(|(a, f)| matches(a, f))
        }
        (Pat::Int { lo, hi, .. } | Pat::Char { lo, hi, .. }, Val::Int(x)) => lo <= x && x <= hi,
        (Pat::Str { value, .. }, Val::Str(x)) => value == x,
        (Pat::Str { value, .. }, Val::Seq(xs)) => {
            value.len() == xs.len()
                && (value.iter().zip(xs))
                    .all(|(b, x)| matches!(x, Val::Int(v) if *v == i128::from(*b)))
        }
        (
            Pat::Slice {
                prefix,
                rest,
                suffix,
                ..
            },
            Val::Seq(xs),
        ) => {
            let (p, s, n) = (prefix.len(), suffix.len(), xs.len());
            let fits = if rest.is_some() { p + s <= n } else { p == n };
            fits && (prefix.iter().zip(xs)).all(|(a, x)| matches(a, x))
                && (suffix.iter().zip(&xs[n - s.min(n)..])).all(|(a, x)| matches(a, x))
        }
        _ => panic!("a pattern of another type: {p:?} against {v:?}"),
    }
}

/// A value `coverage` named, read back: `_` where it names none.
#[derive(Debug)]
enum Named {
    Any,
    Bool(bool),
    Variant(String, Vec<Named>),
    Tuple(Vec<Named>),
    Int(i128),
    Str(Vec<u8>),
    /// A slice: its elements, from the start and (`var`: any number between them) the end.
    Slice(Vec<Named>, bool, Vec<Named>),
    /// At a byte view, `_`: a byte string no literal of the `match` is.
    NotLits(Vec<Vec<u8>>),
}

impl Named {
    fn holds(&self, v: &Val) -> bool {
        match (self, v) {
            (Named::Any, _) => true,
            (Named::Bool(b), Val::Bool(x)) => b == x,
            (Named::Variant(n, ws), Val::Variant(m, fs)) => {
                n == m && ws.iter().zip(fs).all(|(w, f)| w.holds(f))
            }
            (Named::Tuple(ws), Val::Tuple(fs)) => ws.iter().zip(fs).all(|(w, f)| w.holds(f)),
            (Named::Int(n), Val::Int(x)) => n == x,
            (Named::Str(n), Val::Str(x)) => **n == **x,
            (Named::Str(n), Val::Seq(xs)) => {
                n.len() == xs.len()
                    && (n.iter().zip(xs))
                        .all(|(b, x)| matches!(x, Val::Int(v) if *v == i128::from(*b)))
            }
            (Named::Slice(ps, var, ss), Val::Seq(xs)) => {
                let (p, s, n) = (ps.len(), ss.len(), xs.len());
                let fits = if *var { p + s <= n } else { p + s == n };
                fits && (ps.iter().zip(xs)).all(|(w, x)| w.holds(x))
                    && (ss.iter().zip(&xs[n - s.min(n)..])).all(|(w, x)| w.holds(x))
            }
            (Named::NotLits(lits), Val::Seq(xs)) => {
                let bytes: Vec<i128> = (xs.iter())
                    .map(|x| match x {
                        Val::Int(v) => *v,
                        _ => -1,
                    })
                    .collect();
                !(lits.iter()).any(|l| l.iter().map(|b| i128::from(*b)).eq(bytes.iter().copied()))
            }
            _ => false,
        }
    }
}

/// Reads `s`, a value `show` wrote, as a value of type `ty`.
struct Reader<'a> {
    u: &'a Univ,
    s: &'a str,
    /// The byte-string literals of the `match`: a byte view shown `_` is none of them.
    lits: Vec<Vec<u8>>,
}

impl Reader<'_> {
    fn eat(&mut self, tok: &str) -> bool {
        self.s = self.s.trim_start();
        match self.s.strip_prefix(tok) {
            Some(rest) => {
                self.s = rest;
                true
            }
            None => false,
        }
    }

    fn expect(&mut self, tok: &str) {
        assert!(self.eat(tok), "`{tok}` expected at `{}`", self.s);
    }

    fn word(&mut self) -> String {
        self.s = self.s.trim_start();
        let n = (self
            .s
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '-')))
        .unwrap_or(self.s.len());
        let (w, rest) = self.s.split_at(n);
        self.s = rest;
        w.to_string()
    }

    fn read(&mut self, ty: &Ty) -> Named {
        if self.eat("_") {
            return self.any_of(ty);
        }
        match ty {
            Ty::Bool => Named::Bool(match self.word().as_str() {
                "true" => true,
                "false" => false,
                w => panic!("a `Bool` expected, `{w}` found"),
            }),
            Ty::Enum(i) => {
                let v = self.word();
                let (_, fields) = (self.u.enums[*i].1.iter())
                    .find(|(n, _)| *n == v)
                    .unwrap_or_else(|| panic!("`{v}` is no variant of {}", self.u.enums[*i].0));
                let mut args = Vec::new();
                if !fields.is_empty() {
                    self.expect("(");
                    for (k, t) in fields.iter().enumerate() {
                        if k > 0 {
                            self.expect(",");
                        }
                        args.push(self.read(t));
                    }
                    self.expect(")");
                }
                Named::Variant(v, args)
            }
            Ty::Struct(i) => {
                let (name, fields) = &self.u.structs[*i];
                assert_eq!(&self.word(), name);
                self.expect("{");
                let mut args: Vec<Named> = fields.iter().map(|t| self.any_of(t)).collect();
                let (mut named, mut dots) = (0, false);
                while !self.eat("}") {
                    if self.eat("..") {
                        dots = true;
                        continue;
                    }
                    let f = self.word();
                    let k: usize = f[1..].parse().expect("a field `f<k>`");
                    self.expect(":");
                    args[k] = self.read(&fields[k]);
                    // A field it names no value of is left to `..`.
                    assert!(!matches!(args[k], Named::Any), "`{f}: _` written");
                    named += 1;
                    self.eat(",");
                }
                assert_eq!(dots, named < fields.len(), "`..` where fields are left out");
                Named::Tuple(args)
            }
            Ty::Array(t, n) => {
                self.expect("[");
                let args = (0..*n)
                    .map(|k| {
                        if k > 0 {
                            self.expect(",");
                        }
                        self.read(t)
                    })
                    .collect();
                self.expect("]");
                Named::Tuple(args)
            }
            Ty::Int(l, h, name) => {
                let w = self.word();
                if self.eat("::") {
                    assert_eq!(&w, name);
                    return Named::Int(match self.word().as_str() {
                        "MIN" => *l,
                        "MAX" => *h,
                        m => panic!("`{name}::{m}`"),
                    });
                }
                Named::Int(
                    w.parse()
                        .unwrap_or_else(|_| panic!("an integer, `{w}` found")),
                )
            }
            Ty::Char => {
                self.expect("'");
                let (c, rest) = match self.s.strip_prefix('\\') {
                    None => {
                        let c = self.s.chars().next().expect("a `char`");
                        (c as u32, &self.s[c.len_utf8()..])
                    }
                    Some(e) => match e.as_bytes()[0] {
                        b'n' => (10, &e[1..]),
                        b'r' => (13, &e[1..]),
                        b't' => (9, &e[1..]),
                        b'0' => (0, &e[1..]),
                        b'\\' => (92, &e[1..]),
                        b'\'' => (39, &e[1..]),
                        b'x' => (u32::from_str_radix(&e[1..3], 16).expect("hex"), &e[3..]),
                        b => panic!("escape `\\{}`", b as char),
                    },
                };
                self.s = rest;
                self.expect("'");
                Named::Int(i128::from(c))
            }
            // The pool's literals hold no escape.
            Ty::Str(bytes) => {
                self.expect(if *bytes { "b\"" } else { "\"" });
                let end = self.s.find('"').expect("a closing `\"`");
                let value = self.s.as_bytes()[..end].to_vec();
                self.s = &self.s[end + 1..];
                Named::Str(value)
            }
            Ty::Byte => self.read(&Ty::Int(0, 255, "u8")),
            // A byte view's literals alone are shown as one, the strings none is as `_`.
            Ty::Slice(_, true) if self.s.trim_start().starts_with("b\"") => {
                self.read(&Ty::Str(true))
            }
            Ty::Slice(t, _) => {
                self.expect("[");
                let (mut prefix, mut suffix, mut var) = (Vec::new(), Vec::new(), false);
                while !self.eat("]") {
                    if self.eat("..") {
                        var = true;
                    } else if var {
                        suffix.push(self.read(t));
                    } else {
                        prefix.push(self.read(t));
                    }
                    self.eat(",");
                }
                Named::Slice(prefix, var, suffix)
            }
        }
    }

    /// What `_` names at a position of type `ty`: any value, but at a string, which a tested
    /// position shows as `_` when it holds none of the literals, the one string no pattern
    /// names, and at a byte view a byte string none of the literals is.
    fn any_of(&self, ty: &Ty) -> Named {
        match ty {
            Ty::Str(_) => Named::Str(STR_OTHER.as_bytes().to_vec()),
            Ty::Slice(_, true) => Named::NotLits(self.lits.clone()),
            _ => Named::Any,
        }
    }
}

/// `p` as a program writes it.
fn write_pat(p: &Pat, out: &mut String) {
    let list = |args: &[Rc<Pat>], out: &mut String| {
        for (k, a) in args.iter().enumerate() {
            if k > 0 {
                out.push_str(", ");
            }
            write_pat(a, out);
        }
    };
    let ch = |v: i128| match char::from_u32(v as u32) {
        Some(c) if c.is_ascii_alphanumeric() => format!("'{c}'"),
        _ => format!("'\\u{{{v:x}}}'"),
    };
    match p {
        Pat::Any(None) => out.push('_'),
        Pat::Any(Some(b)) => out.push_str(&b.name),
        Pat::At(b, q) => {
            let _ = write!(out, "{} @ ", b.name);
            write_pat(q, out);
        }
        Pat::Or(ps) => {
            out.push('(');
            for (k, q) in ps.iter().enumerate() {
                if k > 0 {
                    out.push_str(" | ");
                }
                write_pat(q, out);
            }
            out.push(')');
        }
        Pat::Bool(b, _) => {
            let _ = write!(out, "{b}");
        }
        Pat::Ctor {
            en, variant, args, ..
        } => {
            let v = variant.strip_prefix(en.as_str()).unwrap_or(variant);
            let _ = write!(out, "{en}::{v}");
            if !args.is_empty() {
                out.push('(');
                list(args, out);
                out.push(')');
            }
        }
        Pat::Struct { st, args, .. } => {
            let _ = write!(out, "{st} {{ ");
            for (k, a) in args.iter().enumerate() {
                let _ = write!(out, "f{k}: ");
                write_pat(a, out);
                out.push_str(", ");
            }
            out.push('}');
        }
        Pat::Array { args, .. } => {
            out.push('[');
            list(args, out);
            out.push(']');
        }
        Pat::Int { lo, hi, .. } if lo == hi => {
            let _ = write!(out, "{lo}");
        }
        Pat::Int { lo, hi, .. } => {
            let _ = write!(out, "{lo}..={hi}");
        }
        Pat::Char { lo, hi, .. } if lo == hi => out.push_str(&ch(*lo)),
        Pat::Char { lo, hi, .. } => {
            let _ = write!(out, "{}..={}", ch(*lo), ch(*hi));
        }
        Pat::Str { value, bytes, .. } => out.push_str(&str_written(value, *bytes)),
        Pat::Slice {
            prefix,
            rest,
            suffix,
            ..
        } => {
            let mut parts = Vec::new();
            for a in prefix {
                let mut s = String::new();
                write_pat(a, &mut s);
                parts.push(s);
            }
            match rest {
                Some(Some(b)) => parts.push(format!("{} @ ..", b.name)),
                Some(None) => parts.push("..".to_string()),
                None => {}
            }
            for a in suffix {
                let mut s = String::new();
                write_pat(a, &mut s);
                parts.push(s);
            }
            let _ = write!(out, "[{}]", parts.join(", "));
        }
    }
}

/// The byte-string literals in `p`, onto `out`.
fn byte_lits(p: &Pat, out: &mut Vec<Vec<u8>>) {
    match p {
        Pat::Str {
            value, bytes: true, ..
        } => out.push(value.to_vec()),
        Pat::Ctor { args, .. } | Pat::Struct { args, .. } | Pat::Array { args, .. } => {
            args.iter().for_each(|a| byte_lits(a, out))
        }
        Pat::Slice { prefix, suffix, .. } => {
            prefix.iter().chain(suffix).for_each(|a| byte_lits(a, out))
        }
        Pat::Or(ps) => ps.iter().for_each(|a| byte_lits(a, out)),
        Pat::At(_, a) => byte_lits(a, out),
        Pat::Any(_) | Pat::Bool(..) | Pat::Int { .. } | Pat::Char { .. } | Pat::Str { .. } => {}
    }
}

/// The matrix as a `match` with its types, for a failure's report.
fn write_match(u: &Univ, ty: &Ty, pats: &[Pat], guarded: &[bool]) -> String {
    let mut out = String::new();
    for (en, vs) in &u.enums {
        let _ = write!(out, "enum {en} {{");
        for (v, fs) in vs {
            let _ = write!(out, " {v}{fs:?},");
        }
        out.push_str(" }\n");
    }
    for (st, fs) in &u.structs {
        let _ = writeln!(out, "struct {st} {fs:?}");
    }
    let _ = writeln!(out, "match <{ty:?}> {{");
    for (p, g) in pats.iter().zip(guarded) {
        out.push_str("    ");
        write_pat(p, &mut out);
        let _ = writeln!(out, "{} => …,", if *g { " if c" } else { "" });
    }
    out.push('}');
    out
}

/// Values the reference may try per matrix: past it the matrix is drawn again.
const CAP: usize = 4000;

/// The matrices a run draws, seeds `0..MATRICES`; `WEIR_COVERAGE_SEEDS=<from>..<to>` draws
/// those instead, for a longer hunt.
const MATRICES: u64 = 3000;

/// What one matrix was: exhaustive or not, and how many arms no value reaches.
struct Tally {
    exhaustive: bool,
    unreached: usize,
    /// The cells `explore` and the `is_useful` calls above visited (`Search::steps`).
    steps: usize,
    /// Whether `explore` met a sub-matrix again.
    pruned: bool,
    /// Whether the scrutinee holds a slice.
    slice: bool,
}

/// Whether a value of `ty` holds a slice.
fn holds_slice(u: &Univ, ty: &Ty) -> bool {
    match ty {
        Ty::Slice(..) => true,
        Ty::Enum(i) => (u.enums[*i].1.iter()).any(|(_, fs)| fs.iter().any(|t| holds_slice(u, t))),
        Ty::Struct(i) => u.structs[*i].1.iter().any(|t| holds_slice(u, t)),
        Ty::Array(t, _) => holds_slice(u, t),
        Ty::Bool | Ty::Int(..) | Ty::Char | Ty::Str(_) | Ty::Byte => false,
    }
}

/// One matrix from `seed`, compared; `None` when its type has more than `CAP` values.
fn one(env: &Env, seed: u64) -> Option<Tally> {
    let mut rng = Rng(seed);
    let mut u = Univ::default();
    let depth = rng.below(4);
    let ty = u.gen_ty(&mut rng, depth);
    let arms = 1 + rng.below(8);
    let pats: Vec<Pat> = (0..arms).map(|_| u.gen_pat(&mut rng, &ty, true)).collect();
    let guarded: Vec<bool> = (0..arms).map(|_| rng.pct(15)).collect();
    let vals = values(&u, &ty, &reps_of(&pats), CAP)?;
    let unguarded_match = |v: &Val, upto: usize| {
        (pats[..upto].iter().zip(&guarded)).any(|(p, g)| !g && matches(p, v))
    };
    let reached: Vec<bool> = (0..arms)
        .map(|i| (vals.iter()).any(|v| matches(&pats[i], v) && !unguarded_match(v, i)))
        .collect();
    let missing = vals.iter().find(|v| !unguarded_match(v, arms));
    let cov = coverage(env, &u.enums(), &pats, &guarded);
    let shown = || write_match(&u, &ty, &pats, &guarded);
    assert!(!cov.too_large, "seed {seed}: too large\n{}", shown());
    assert_eq!(
        cov.reached,
        reached,
        "seed {seed}: arms reached (coverage, then reference)\n{}",
        shown()
    );
    assert_eq!(
        cov.missing.is_some(),
        missing.is_some(),
        "seed {seed}: coverage names {:?}, the reference misses {missing:?}\n{}",
        cov.missing,
        shown()
    );
    // `is_useful` alone, as the second look at an arm judges it: each arm against the
    // unguarded arms before it, and `_` against them all.
    let mut interned = HashSet::new();
    let erased: Vec<Rc<Pat>> = pats.iter().map(|p| erase(p, &mut interned)).collect();
    let enums = u.enums();
    let mut s = Search {
        enums: &enums,
        guarded: &guarded,
        wild: erase(&Pat::Any(None), &mut interned),
        interned: interned.clone(),
        steps: 0,
        reached: Vec::new(),
        seen: HashSet::new(),
        pruned: false,
        useful: HashMap::new(),
        path: HashMap::new(),
        witness: None,
    };
    let before = |n: usize| -> Vec<Vec<Rc<Pat>>> {
        (0..n)
            .filter(|&j| !guarded[j])
            .map(|j| vec![erased[j].clone()])
            .collect()
    };
    for (i, e) in erased.iter().enumerate() {
        let useful = s.is_useful(before(i), vec![e.clone()]);
        assert_eq!(
            useful,
            reached[i],
            "seed {seed}: `is_useful` for arm {i}\n{}",
            shown()
        );
    }
    let mut e = Search {
        enums: &enums,
        guarded: &guarded,
        wild: s.wild.clone(),
        interned: HashSet::new(),
        steps: 0,
        reached: vec![false; arms],
        seen: HashSet::new(),
        pruned: false,
        useful: HashMap::new(),
        path: HashMap::new(),
        witness: None,
    };
    let rows = (erased.iter().enumerate())
        .map(|(arm, p)| CovRow {
            pats: vec![p.clone()],
            arm,
        })
        .collect();
    e.explore(&[Vec::new()], rows);
    let any = s.wild.clone();
    let useful = s.is_useful(before(arms), vec![any]);
    assert_eq!(
        useful,
        missing.is_some(),
        "seed {seed}: `is_useful` for `_`\n{}",
        shown()
    );
    if let Some(m) = &cov.missing {
        let mut lits = Vec::new();
        pats.iter().for_each(|p| byte_lits(p, &mut lits));
        let mut r = Reader { u: &u, s: m, lits };
        let named = r.read(&ty);
        assert!(
            r.s.trim().is_empty(),
            "seed {seed}: `{m}` read to `{}`",
            r.s
        );
        let held: Vec<&Val> = vals.iter().filter(|v| named.holds(v)).collect();
        assert!(
            !held.is_empty(),
            "seed {seed}: `{m}` names no value\n{}",
            shown()
        );
        if let Some(v) = held.iter().copied().find(|v| unguarded_match(v, arms)) {
            panic!(
                "seed {seed}: `{m}` holds {v:?}, which an arm matches\n{}",
                shown()
            );
        }
    }
    let picks = |tree: &Tree, how: &str| {
        for (k, v) in vals.iter().enumerate() {
            // A guard's answer, fixed per arm and value.
            let guard = |arm: usize| {
                (seed ^ ((arm as u64) << 20) ^ ((k as u64) << 7)).count_ones() % 2 == 0
            };
            let want = (0..arms).find(|&i| matches(&pats[i], v) && (!guarded[i] || guard(i)));
            let got = run(tree, v, &guard);
            assert_eq!(
                got,
                Ok(want),
                "seed {seed}: the {how} picks for {v:?}\n{}",
                shown()
            );
        }
    };
    let by_value = rng.pct(50);
    let mut errors = Vec::new();
    let kept = (pats.clone(), cov.reached.as_slice());
    let tree = compile(
        &enums,
        kept,
        guarded.clone(),
        by_value,
        Span::default(),
        &mut errors,
    );
    assert!(errors.is_empty(), "seed {seed}: {errors:?}\n{}", shown());
    picks(&tree, "tree");
    let rows: Vec<Row> = (pats.iter().enumerate())
        .filter(|(arm, _)| cov.reached[*arm])
        .map(|(arm, p)| Row {
            pats: vec![Rc::new(p.clone())],
            binds: None,
            arm,
        })
        .collect();
    let mut c = Compiler {
        enums: &enums,
        errors: &mut errors,
        by_value,
        guarded: guarded.clone(),
        work: 0,
        limit: MAX_WORK,
        chain: true,
        wild: Rc::new(Pat::Any(None)),
    };
    let chain = c.compile(&[Vec::new()], &rows);
    assert!(errors.is_empty(), "seed {seed}: {errors:?}\n{}", shown());
    picks(&chain, "chain");
    Some(Tally {
        exhaustive: missing.is_none(),
        unreached: reached.iter().filter(|r| !**r).count(),
        steps: s.steps + e.steps,
        pruned: e.pruned,
        slice: holds_slice(&u, &ty),
    })
}

/// The value at `occ` in `v`.
fn at<'v>(v: &'v Val, occ: &Occ) -> &'v Val {
    occ.iter().fold(v, |v, &i| match v {
        Val::Variant(_, fs) | Val::Tuple(fs) => &fs[i as usize],
        Val::Seq(xs) => match SliceStep::of(i) {
            SliceStep::Elem(k) => &xs[k as usize],
            SliceStep::FromEnd(j) => &xs[xs.len() - j as usize],
            SliceStep::Rest(..) | SliceStep::Front(..) | SliceStep::Back(..) => {
                panic!("a view is bound, never tested")
            }
        },
        _ => panic!("no field {i} in {v:?}"),
    })
}

/// The arm `t` picks for `v`, `guard` answering each guard; `Err` where it has no way on.
fn run(t: &Tree, v: &Val, guard: &dyn Fn(usize) -> bool) -> Result<Option<usize>, String> {
    let holds = |tests: &[(Occ, Rc<Pat>)]| tests.iter().all(|(o, p)| matches(p, at(v, o)));
    match t {
        Tree::Leaf { arm, .. } => Ok(Some(*arm)),
        Tree::Guard {
            arm, tests, rest, ..
        } => match holds(tests) && guard(*arm) {
            true => Ok(Some(*arm)),
            false => run(rest, v, guard),
        },
        Tree::Test { tests, then, els } => run(if holds(tests) { then } else { els }, v, guard),
        Tree::Switch { occ, cases, .. } => {
            let Val::Variant(name, _) = at(v, occ) else {
                return Err(format!("a switch on {occ:?}, no variant"));
            };
            let case = cases
                .iter()
                .find(|c| c.alts.iter().any(|a| a.variant == *name));
            let case = case.ok_or_else(|| format!("no case of {name} at {occ:?}"))?;
            run(&case.then, v, guard)
        }
        Tree::Int {
            occ,
            cases,
            default,
            ..
        } => {
            let Val::Int(x) = at(v, occ) else {
                return Err(format!("an integer test on {occ:?}, no integer"));
            };
            match (cases.iter().find(|c| c.lo <= *x && *x <= c.hi), default) {
                (Some(c), _) => run(&c.then, v, guard),
                (None, Some(d)) => run(d, v, guard),
                (None, None) => Err(format!("no case of {x} at {occ:?}")),
            }
        }
        Tree::Str {
            occ,
            cases,
            default,
            ..
        } => {
            // A byte view's value is its bytes.
            let x: Rc<[u8]> = match at(v, occ) {
                Val::Str(x) => x.clone(),
                Val::Seq(xs) => (xs.iter())
                    .map(|x| match x {
                        Val::Int(b) => u8::try_from(*b).expect("a byte"),
                        _ => panic!("a byte view's element is a byte"),
                    })
                    .collect(),
                _ => return Err(format!("a string test on {occ:?}, no string")),
            };
            match cases.iter().find(|c| c.value == x) {
                Some(c) => run(&c.then, v, guard),
                None => run(default, v, guard),
            }
        }
        Tree::Bool { occ, t, f, .. } => match at(v, occ) {
            Val::Bool(b) => run(if *b { t } else { f }, v, guard),
            _ => Err(format!("a `Bool` test on {occ:?}, no `Bool`")),
        },
        Tree::Slice {
            occ,
            cases,
            var,
            default,
            ..
        } => {
            let Val::Seq(xs) = at(v, occ) else {
                return Err(format!("a slice test on {occ:?}, no slice"));
            };
            let n = xs.len();
            if let Some((_, t)) = cases.iter().find(|(len, _)| *len == n) {
                return run(t, v, guard);
            }
            match (var, default) {
                (Some((len, t)), _) if n >= len.arity() => run(t, v, guard),
                (_, Some(d)) => run(d, v, guard),
                _ => Err(format!("no case of length {n} at {occ:?}")),
            }
        }
        Tree::Struct { then, .. } | Tree::Array { then, .. } => run(then, v, guard),
        Tree::Fail => Ok(None),
    }
}

#[test]
fn coverage_agrees_with_enumeration() {
    let env = Env::new(&Program::default());
    let seeds = match std::env::var("WEIR_COVERAGE_SEEDS") {
        Ok(r) => {
            let (a, b) = r.split_once("..").expect("`<from>..<to>`");
            Some(a.parse().expect("a seed")..b.parse().expect("a seed"))
        }
        Err(_) => None,
    };
    let pinned = seeds.is_none();
    let seeds = seeds.unwrap_or(0..MATRICES);
    let n = (seeds.end - seeds.start) as usize;
    let tallies: Vec<Tally> = seeds.filter_map(|seed| one(&env, seed)).collect();
    let exhaustive = tallies.iter().filter(|t| t.exhaustive).count();
    let unreached = tallies.iter().filter(|t| t.unreached > 0).count();
    let pruned = tallies.iter().filter(|t| t.pruned).count();
    let slices = tallies.iter().filter(|t| t.slice).count();
    let steps: usize = tallies.iter().map(|t| t.steps).sum();
    // The draw stays a mix: few matrices past the cap (the deep products), exhaustive and
    // missing ones each a fifth or more, an arm no value reaches in a tenth or more, a slice
    // in a fifth or more.
    let compared = tallies.len();
    let mix = format!(
        "{compared} of {n} compared, {exhaustive} exhaustive, {unreached} unreached, {pruned} \
         pruned, {slices} with a slice, {steps} steps"
    );
    assert!(compared * 10 >= n * 9, "{mix}");
    assert!(
        exhaustive * 5 >= compared && (compared - exhaustive) * 5 >= compared,
        "{mix}"
    );
    assert!(unreached * 10 >= compared, "{mix}");
    assert!(pruned * 20 >= compared, "{mix}");
    assert!(slices * 5 >= compared, "{mix}");
    eprintln!("{mix}");
    // The search's cost, which decides where a `match` is too large (`MAX_COVERAGE`): each
    // sub-matrix met again, each position no row tests and each row an earlier one shadows
    // left out, as `explore` and `is_useful` leave them.
    if pinned {
        assert_eq!(steps, 126_540, "{mix}");
    }
}

/// Whether `t` holds a chain's step.
fn has_test(t: &Tree) -> bool {
    match t {
        Tree::Test { .. } => true,
        Tree::Leaf { .. } | Tree::Fail => false,
        Tree::Guard { rest, .. } => has_test(rest),
        Tree::Switch { cases, .. } => cases.iter().any(|c| has_test(&c.then)),
        Tree::Int { cases, default, .. } => {
            cases.iter().any(|c| has_test(&c.then)) || default.as_deref().is_some_and(has_test)
        }
        Tree::Bool { t, f, .. } => has_test(t) || has_test(f),
        Tree::Str { cases, default, .. } => {
            cases.iter().any(|c| has_test(&c.then)) || has_test(default)
        }
        Tree::Slice {
            cases,
            var,
            default,
            ..
        } => {
            cases.iter().any(|(_, t)| has_test(t))
                || var.as_ref().is_some_and(|(_, t)| has_test(t))
                || default.as_deref().is_some_and(has_test)
        }
        Tree::Struct { then, .. } | Tree::Array { then, .. } => has_test(then),
    }
}

/// `match` over a struct of `n` `Bool`s, one arm per pair `(i, i + k)` for `k` in `ks` testing
/// both `true`, then `_`.
fn pairs(n: usize, ks: &[usize]) -> Vec<Pat> {
    let span = Span::default();
    let mut pats = Vec::new();
    for &k in ks {
        for i in 0..n {
            let args = (0..n)
                .map(|j| match j == i || j == (i + k) % n {
                    true => Rc::new(Pat::Bool(true, span)),
                    false => Rc::new(Pat::Any(None)),
                })
                .collect();
            pats.push(Pat::Struct {
                st: "F".into(),
                written: "F".into(),
                span,
                fields: (0..n).map(|f| format!("f{f}")).collect(),
                args,
            });
        }
    }
    pats.push(Pat::Any(None));
    pats
}

#[test]
fn a_match_past_its_tree_budget_is_a_chain() {
    let compiled = |pats: Vec<Pat>| {
        let reached = vec![true; pats.len()];
        let guarded = vec![false; pats.len()];
        let mut errors = Vec::new();
        let t = compile(
            &Enums::new(),
            (pats, &reached),
            guarded,
            true,
            Span::default(),
            &mut errors,
        );
        assert!(errors.is_empty(), "{errors:?}");
        t
    };
    // 6 arms over 6 `Bool`s stay a tree; 64 over 16 pass the budget, 64 steps a pattern node
    // (17 an arm, 1 the `_`), at least 2¹².
    assert_eq!(exact_budget(&pairs(6, &[1])), 1 << 12);
    assert!(!has_test(&compiled(pairs(6, &[1]))));
    let pats = pairs(16, &[1, 2, 3, 5]);
    let limit = exact_budget(&pats);
    assert_eq!(limit, 64 * (64 * 17 + 1));
    assert!(has_test(&compiled(pats.clone())));
    // A tree of `pats` built with at most `limit` steps, and the steps it took.
    let tree = |pats: Vec<Pat>, limit: usize| {
        let rows: Vec<Row> = (pats.into_iter().enumerate())
            .map(|(arm, p)| Row {
                pats: vec![Rc::new(p)],
                binds: None,
                arm,
            })
            .collect();
        let mut errors = Vec::new();
        let enums = Enums::new();
        let mut c = Compiler {
            enums: &enums,
            errors: &mut errors,
            by_value: true,
            guarded: vec![false; rows.len()],
            work: 0,
            limit,
            chain: false,
            wild: Rc::new(Pat::Any(None)),
        };
        let t = c.compile(&[Vec::new()], &rows);
        (format!("{t:?}"), c.work)
    };
    // The tree it tries first stops once past the budget: each node left then charges once.
    let (_, work) = tree(pats, limit);
    assert!(
        limit < work && work < 2 * limit,
        "{work} steps past {limit}"
    );
    // A tree taking exactly its budget is whole; one step short, it is not.
    let (whole, work) = tree(pairs(6, &[1]), usize::MAX);
    assert_eq!(tree(pairs(6, &[1]), work), (whole.clone(), work));
    assert_ne!(tree(pairs(6, &[1]), work - 1).0, whole);
}

/// A segment's view step survives its code at the bounds a pattern can write (`Front` and
/// `Back` told apart by their counts' order), and a pattern's segments stand for at most
/// `MAX_SEGMENTS` elements: that many make a slice pattern with the view bound, one more is
/// refused before any `_` is made.
#[test]
fn segment_steps_and_bound() {
    let m = MAX_SIDE as u32;
    for step in [
        SliceStep::Front(0, 1),
        SliceStep::Front(m - 1, m),
        SliceStep::Back(1, 0),
        SliceStep::Back(m, m - 1),
        SliceStep::Back(m, 0),
        SliceStep::Rest(m, m),
        SliceStep::FromEnd(1),
        SliceStep::Elem(m),
    ] {
        assert_eq!(SliceStep::of(step.code()), step);
    }
    let mut env = Env::new(&Program::default());
    let seg = |width: u64| ast::Pattern::Segment {
        binder: Some(ident("s")),
        width,
        span: Span::default(),
    };
    let rest = ast::Pattern::Rest(None, Span::default());
    for (n, refused) in [(MAX_SEGMENTS, false), (MAX_SEGMENTS + 1, true)] {
        let parts = [
            ast::Pattern::Wildcard(Span::default()),
            rest.clone(),
            seg(n),
        ];
        let mut errors = Vec::new();
        let pat = array_pat(&mut env, (&parts, Span::default()), None, None, &mut errors);
        assert_eq!(errors.is_empty(), !refused, "{n} elements: {errors:?}");
        if refused {
            continue;
        }
        let Pat::Slice { suffix, parts, .. } = pat else {
            panic!("a slice pattern: {pat:?}")
        };
        let n = n as u32;
        assert_eq!(suffix.len() as u32, n);
        assert_eq!(parts, vec![(ident("s"), SliceStep::Back(n, 0))]);
    }
}

/// A slice pattern writes at most `MAX_SIDE` elements on one side of its `..`, as many as a
/// `SliceStep::Rest` code holds: `MAX_SIDE` of them is a slice pattern, one more is refused.
#[test]
fn a_slice_pattern_side_is_bounded() {
    let mut env = Env::new(&Program::default());
    for (n, refused) in [(MAX_SIDE, false), (MAX_SIDE + 1, true)] {
        let mut parts = vec![ast::Pattern::Wildcard(Span::default()); n];
        parts.push(ast::Pattern::Rest(None, Span::default()));
        let mut errors = Vec::new();
        let pat = array_pat(&mut env, (&parts, Span::default()), None, None, &mut errors);
        assert_eq!(errors.is_empty(), !refused, "{n} elements: {errors:?}");
        assert_eq!(matches!(pat, Pat::Slice { .. }), !refused, "{n} elements");
    }
}
