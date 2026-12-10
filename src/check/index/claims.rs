//! `Index::fn_claims`: what native code may assume of a function's values (design decision
//! 94), read once from the facts the checker proves of every call's arguments (R-EntryFact
//! clause 3) and of every return (R-EnsureFact clause 2): ranges of the values a call holds in
//! registers, and relations between two of them. An atom speaks of the values at entry, so
//! native code states each of the SSA values passed and returned, never of memory read later.

use super::super::facts::RESULT;
use super::*;

/// A value a call holds in a register: an integer parameter, the length of a view parameter
/// (its second word), or the integer result. Parameters by position among the declared ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimValue {
    Param(usize),
    Len(usize),
    Result,
}

/// `lo ..= hi`, the values `value` of integer type `ty` takes (`Int` as `i64`): within the
/// type's range, narrower than it and never empty, so LLVM's `range` can state it (`new`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimRange {
    value: ClaimValue,
    ty: IntTy,
    lo: i128,
    hi: i128,
}

impl ClaimRange {
    /// `lo ..= hi` of `value`, unless that is empty, leaves `ty`'s range or is all of it.
    pub fn new(value: ClaimValue, ty: IntTy, lo: i128, hi: i128) -> Option<ClaimRange> {
        let (min, max) = type_range(ty);
        let narrower = min <= lo && lo <= hi && hi <= max && (lo, hi) != (min, max);
        narrower.then_some(ClaimRange { value, ty, lo, hi })
    }

    pub fn value(self) -> ClaimValue {
        self.value
    }

    pub fn ty(self) -> IntTy {
        self.ty
    }

    pub fn lo(self) -> i128 {
        self.lo
    }

    pub fn hi(self) -> i128 {
        self.hi
    }
}

/// A relation's comparison: its sides are ordered so that no other is needed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimCmp {
    Lt,
    Le,
    Eq,
    Ne,
}

/// `lhs cmp rhs`, two values of integer type `ty`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Relation {
    pub lhs: ClaimValue,
    pub cmp: ClaimCmp,
    pub rhs: ClaimValue,
    pub ty: IntTy,
}

/// Ranges and relations that hold together.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Claims {
    pub ranges: Box<[ClaimRange]>,
    pub relations: Box<[Relation]>,
}

impl Claims {
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty() && self.relations.is_empty()
    }
}

/// What native code may assume of a function's values: `entry` of the arguments as the body
/// receives them, `result` of the result and those arguments once a call returns.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FnClaims {
    pub entry: Claims,
    pub result: Claims,
}

/// One side of an atom: a value plus a constant, or a constant.
enum Side {
    Value(ClaimValue, IntTy, i128),
    Const(i128),
}

/// The bounds the atoms put on one value, before its type's range and `!=` atoms cut them.
struct Bounds {
    value: ClaimValue,
    ty: IntTy,
    lo: i128,
    hi: i128,
    not: Vec<i128>,
}

/// The atoms of one clause read into claims.
#[derive(Default)]
struct Reading {
    bounds: Vec<Bounds>,
    relations: Vec<Relation>,
}

impl Reading {
    fn bounds(&mut self, value: ClaimValue, ty: IntTy) -> &mut Bounds {
        let at = match self.bounds.iter().position(|b| b.value == value) {
            Some(i) => i,
            None => {
                let (lo, hi) = type_range(ty);
                self.bounds.push(Bounds {
                    value,
                    ty,
                    lo,
                    hi,
                    not: Vec::new(),
                });
                self.bounds.len() - 1
            }
        };
        &mut self.bounds[at]
    }

    /// Reads `l op r`, a value against a constant or two values of one type; any other atom,
    /// and a relation no comparison of the two values states, is left out.
    fn atom(&mut self, l: Side, op: FactOp, r: Side) {
        match (l, r) {
            (Side::Value(a, ty, ka), Side::Const(c)) => self.bound(a, ty, op, c - ka),
            (Side::Const(c), Side::Value(b, ty, kb)) => self.bound(b, ty, flip(op), c - kb),
            (Side::Value(a, ta, ka), Side::Value(b, tb, kb)) if ta == tb => {
                if let Some((lhs, cmp, rhs)) = relation(a, op, b, kb - ka) {
                    self.relations.push(Relation {
                        lhs,
                        cmp,
                        rhs,
                        ty: ta,
                    });
                }
            }
            _ => {}
        }
    }

    /// `v op c`.
    fn bound(&mut self, v: ClaimValue, ty: IntTy, op: FactOp, c: i128) {
        let b = self.bounds(v, ty);
        match op {
            FactOp::Lt => b.hi = b.hi.min(c - 1),
            FactOp::Le => b.hi = b.hi.min(c),
            FactOp::Gt => b.lo = b.lo.max(c + 1),
            FactOp::Ge => b.lo = b.lo.max(c),
            FactOp::Eq => (b.lo, b.hi) = (b.lo.max(c), b.hi.min(c)),
            FactOp::Ne => b.not.push(c),
        }
    }

    fn finish(self) -> Claims {
        let ranges = (self.bounds.into_iter())
            .filter_map(|mut b| {
                // A `!=` cuts a range only at an end, which may bring another's value there:
                // each cut takes one, so there are at most as many as `!=`s.
                for _ in 0..b.not.len() {
                    if b.not.contains(&b.lo) {
                        b.lo += 1;
                    } else if b.not.contains(&b.hi) {
                        b.hi -= 1;
                    }
                }
                ClaimRange::new(b.value, b.ty, b.lo, b.hi)
            })
            .collect();
        Claims {
            ranges,
            relations: self.relations.into(),
        }
    }
}

/// `a op b + d` as a comparison of `a` and `b` alone that it implies, ordered as `ClaimCmp`
/// needs; `None` where none but a weaker one than `op` states holds.
fn relation(
    a: ClaimValue,
    op: FactOp,
    b: ClaimValue,
    d: i128,
) -> Option<(ClaimValue, ClaimCmp, ClaimValue)> {
    match op {
        FactOp::Gt => relation(b, FactOp::Lt, a, -d),
        FactOp::Ge => relation(b, FactOp::Le, a, -d),
        FactOp::Le => relation(a, FactOp::Lt, b, d + 1),
        FactOp::Lt if d <= 0 => Some((a, ClaimCmp::Lt, b)),
        FactOp::Lt if d == 1 => Some((a, ClaimCmp::Le, b)),
        FactOp::Eq if d == 0 => Some((a, ClaimCmp::Eq, b)),
        FactOp::Ne if d == 0 => Some((a, ClaimCmp::Ne, b)),
        FactOp::Lt | FactOp::Eq | FactOp::Ne => None,
    }
}

/// `c op v` as `v op' c`.
fn flip(op: FactOp) -> FactOp {
    match op {
        FactOp::Lt => FactOp::Gt,
        FactOp::Le => FactOp::Ge,
        FactOp::Gt => FactOp::Lt,
        FactOp::Ge => FactOp::Le,
        FactOp::Eq => FactOp::Eq,
        FactOp::Ne => FactOp::Ne,
    }
}

/// The values of `ty` on every target `weir build` serves (64-bit `usize`).
fn type_range(ty: IntTy) -> (i128, i128) {
    (ty.min_val(), ty.max_val())
}

/// The fixed-width type an integer type is held at: `Int` is an `i64`.
fn held_int(ty: &Ty) -> Option<IntTy> {
    match ty {
        Ty::Int => Some(IntTy::I64),
        Ty::Fixed(it) => Some(*it),
        _ => None,
    }
}

/// The value `path` names in `f`'s facts, `result` among them where `subject`: a parameter of
/// integer type, the length of a parameter that is one borrow of a slice or byte view (in the
/// borrow, so no write the call makes changes it), or an integer result.
fn value_of(f: &FnDecl, path: &[String], subject: bool) -> Option<(ClaimValue, IntTy)> {
    let param = |name: &str| f.params.iter().position(|p| p.name == name);
    match path {
        [r] if subject && r == RESULT => Some((ClaimValue::Result, held_int(&f.ret)?)),
        [p] => {
            let i = param(p)?;
            Some((ClaimValue::Param(i), held_int(&f.params[i].ty)?))
        }
        [p, len] if len == "len" => {
            let i = param(p)?;
            let Ty::Borrow(_, t, _) = &f.params[i].ty else {
                return None;
            };
            matches!(**t, Ty::Slice(..) | Ty::Bytes(None))
                .then_some((ClaimValue::Len(i), IntTy::Usize))
        }
        _ => None,
    }
}

/// Fact term `t` as a side of an atom of `f`'s; `None` for a `const` without a value or a path
/// naming no value `value_of` reads.
fn side(f: &FnDecl, t: &FactTerm, subject: bool) -> Option<Side> {
    let k = t.constant()?;
    if t.path.is_empty() {
        return Some(Side::Const(k));
    }
    let (v, ty) = value_of(f, &t.path, subject)?;
    Some(Side::Value(v, ty, k))
}

/// The claims `facts` make, each read with `result` a value where `subject`.
fn read<'r>(f: &FnDecl, facts: impl Iterator<Item = &'r Require>, subject: bool) -> Claims {
    let mut r = Reading::default();
    for a in facts {
        if let (Some(l), Some(rt)) = (side(f, &a.lhs, subject), side(f, &a.rhs, subject)) {
            r.atom(l, a.op, rt);
        }
    }
    r.finish()
}

impl Index<'_> {
    /// What native code may assume of function `name`'s values (`FnClaims`): its declared entry
    /// facts and unguarded result facts; `None` where they make no claim. Read of an accepted
    /// program's index only: native lowering lowers no other.
    pub fn fn_claims(&self, name: &str) -> Option<&Arc<FnClaims>> {
        self.claims.get_or_init(|| self.all_claims()).get(name)
    }

    fn all_claims(&self) -> crate::fxhash::FxMap<Box<str>, Arc<FnClaims>> {
        let mut all = crate::fxhash::FxMap::default();
        for f in &self.program().fns {
            let unguarded = f.ensures.iter().filter(|e| e.guard.is_none());
            let claims = FnClaims {
                entry: read(f, f.requires.iter(), false),
                result: read(f, unguarded.map(|e| &e.fact), true),
            };
            if !(claims.entry.is_empty() && claims.result.is_empty()) {
                all.insert(f.name.as_str().into(), Arc::new(claims));
            }
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term(path: &[&str], k: i128) -> FactTerm {
        FactTerm {
            path: path.iter().map(|s| s.to_string()).collect(),
            offset: k,
            consts: Vec::new(),
        }
    }

    /// `fn f(i: u8, s: &Bytes, n: i32, m: Int) -> usize` with `requires` and `ensures` atoms.
    fn claims(requires: &[Require], ensures: &[Require]) -> FnClaims {
        let src = "fn f(i: u8, s: &Bytes, n: i32, m: Int) -> usize { 0usize }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let mut f = prog.fns[0].clone();
        f.requires = requires.to_vec();
        f.ensures = (ensures.iter())
            .map(|a| Ensure {
                guard: None,
                fact: a.clone(),
            })
            .collect();
        FnClaims {
            entry: read(&f, f.requires.iter(), false),
            result: read(&f, f.ensures.iter().map(|e| &e.fact), true),
        }
    }

    fn atom(lhs: FactTerm, op: FactOp, rhs: FactTerm) -> Require {
        Require {
            lhs,
            op,
            rhs,
            span: Span::default(),
        }
    }

    #[test]
    fn ranges_are_the_atoms_against_constants_within_the_type() {
        let c = claims(
            &[
                atom(term(&["i"], 0), FactOp::Lt, term(&[], 64)),
                atom(term(&[], 3), FactOp::Le, term(&["i"], 1)),
                atom(term(&["n"], 0), FactOp::Ne, term(&[], i128::from(i32::MIN))),
                atom(term(&["n"], 0), FactOp::Ne, term(&[], i128::from(i32::MAX))),
                atom(
                    term(&["n"], 0),
                    FactOp::Ne,
                    term(&[], i128::from(i32::MAX) - 1),
                ),
                atom(term(&["s", "len"], 0), FactOp::Gt, term(&[], 0)),
                atom(term(&["s", "len"], 0), FactOp::Eq, term(&[], 9)),
                // A field of a view other than its length is no value.
                atom(term(&["s", "data"], 0), FactOp::Lt, term(&[], 5)),
                atom(term(&["m"], 2), FactOp::Lt, term(&[], 10)),
                atom(term(&["m"], 0), FactOp::Ge, term(&[], 0)),
            ],
            &[atom(term(&["result"], 0), FactOp::Le, term(&[], 31))],
        );
        let range = |value, ty, lo, hi| ClaimRange { value, ty, lo, hi };
        assert_eq!(
            &c.entry.ranges[..],
            [
                range(ClaimValue::Param(0), IntTy::U8, 2, 63),
                range(
                    ClaimValue::Param(2),
                    IntTy::I32,
                    i128::from(i32::MIN) + 1,
                    i128::from(i32::MAX) - 2
                ),
                range(ClaimValue::Len(1), IntTy::Usize, 9, 9),
                range(ClaimValue::Param(3), IntTy::I64, 0, 7),
            ]
        );
        assert_eq!(
            &c.result.ranges[..],
            [range(ClaimValue::Result, IntTy::Usize, 0, 31)]
        );
    }

    #[test]
    fn relations_hold_between_values_of_one_type_with_no_offset_left() {
        let (r, len, n) = (&["result"][..], &["s", "len"][..], &["n"][..]);
        let (rv, lv) = (ClaimValue::Result, ClaimValue::Len(1));
        // Each atom alone, and the relation it states, if any.
        let cases = [
            ((r, 1), FactOp::Le, (len, 0), Some((rv, ClaimCmp::Lt, lv))),
            ((len, 0), FactOp::Ge, (r, 0), Some((rv, ClaimCmp::Le, lv))),
            ((r, 0), FactOp::Lt, (len, 2), None),
            ((r, 0), FactOp::Lt, (n, 0), None),
            ((r, 0), FactOp::Lt, (len, 1), Some((rv, ClaimCmp::Le, lv))),
            ((r, 3), FactOp::Lt, (len, 0), Some((rv, ClaimCmp::Lt, lv))),
            ((len, 0), FactOp::Gt, (r, 0), Some((rv, ClaimCmp::Lt, lv))),
            ((r, 0), FactOp::Le, (len, 0), Some((rv, ClaimCmp::Le, lv))),
            ((r, 0), FactOp::Le, (len, 1), None),
            ((r, 0), FactOp::Eq, (len, 0), Some((rv, ClaimCmp::Eq, lv))),
            ((r, 0), FactOp::Eq, (len, 1), None),
            ((r, 0), FactOp::Ne, (len, 0), Some((rv, ClaimCmp::Ne, lv))),
            ((r, 0), FactOp::Ne, (len, -1), None),
            ((len, 0), FactOp::Gt, (r, 1), Some((rv, ClaimCmp::Lt, lv))),
            ((len, 0), FactOp::Ge, (r, 1), Some((rv, ClaimCmp::Lt, lv))),
        ];
        for ((lp, lk), op, (rp, rk), want) in cases {
            let a = atom(term(lp, lk), op, term(rp, rk));
            let c = claims(&[], std::slice::from_ref(&a));
            let want = want.map(|(lhs, cmp, rhs)| Relation {
                lhs,
                cmp,
                rhs,
                ty: IntTy::Usize,
            });
            assert_eq!(c.result.relations.first(), want.as_ref(), "{a:?}");
        }
    }

    #[test]
    fn a_range_the_type_already_has_or_no_value_has_is_no_claim() {
        let c = claims(
            &[
                atom(term(&["i"], 0), FactOp::Le, term(&[], 255)),
                atom(term(&["n"], 0), FactOp::Lt, term(&[], 0)),
                atom(term(&["n"], 0), FactOp::Gt, term(&[], 0)),
                // `4 ..= 5` less both ends.
                atom(term(&["m"], 0), FactOp::Ge, term(&[], 4)),
                atom(term(&["m"], 0), FactOp::Le, term(&[], 5)),
                atom(term(&["m"], 0), FactOp::Ne, term(&[], 4)),
                atom(term(&["m"], 0), FactOp::Ne, term(&[], 5)),
            ],
            &[],
        );
        assert!(c.entry.is_empty(), "{c:?}");
    }
}
