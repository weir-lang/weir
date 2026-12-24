//! A `const` named in a pattern (surface.md §5 "Patterns"): the literal pattern of its value,
//! which coverage and the decision tree need before any code runs. The value is read off the
//! initialiser: a literal, another such `const`, operators over them, or a struct, a variant, a
//! tuple or an array of such values.

use std::convert::Infallible;
use std::rc::Rc;

use super::super::super::SRule;
use super::super::super::read::ast::{self, BinOp, UnOp};
use super::super::env::{Env, Head};
use super::super::ity::{IRegion, ITy};
use super::resolve::{int_pat, payload_of, resolve_inner, struct_fields};
use super::{Pat, PatError};
use crate::syntax::{IntTy, Mutability, Span, Ty};

/// How many `const`s and operators deep a value is read: what a chain of `const`s may nest
/// beyond the parser's limit on one initialiser.
const MAX_DEPTH: u32 = 1 << 14;

/// The most structs, variants, arrays and values a `const`'s pattern is made of.
const MAX_PARTS: usize = 1 << 12;

/// Why a `const` is no pattern.
enum Unread {
    /// Of a type, its own or a part's, no pattern compares.
    Type(Ty),
    /// Code computes it, or a part of it.
    Runs,
    /// Two values of this struct or enum are equal by an `Eq` the program wrote.
    OwnEq(String),
    /// It has more than `MAX_PARTS` parts.
    Large,
}

/// `std::cmp`'s `Eq`, and the derive that compares part by part.
const EQ: &str = "Eq__std__cmp";
const DERIVE_EQ: &str = "DeriveEq__std__cmp";

/// What an initialiser is worth.
#[derive(Clone, Debug, PartialEq)]
pub(in crate::surface::lower) enum Value {
    Int(i128),
    Bool(bool),
    Char(char),
    Str(String),
    Bytes(Vec<u8>),
}

/// The `const` that `path` names in a pattern, if any, reporting nothing: `C`, `m::C`, `T::C` or
/// `Self::C`, `self_head` the type `Self` is.
pub(super) fn const_at(
    env: &mut Env,
    path: &[ast::Ident],
    self_head: Option<&str>,
) -> Option<String> {
    let file = path.first()?.span.file;
    if let [one] = path {
        return env.const_named(file, &one.name).map(str::to_string);
    }
    let reported = env.report.mark();
    let core = match (path, self_head) {
        ([s, last], Some(head)) if s.name == "Self" => env.type_member(file, head, "Self", last),
        ([s, _], None) if s.name == "Self" => None,
        _ => env.resolve_item_path(path),
    };
    let clean = env.report.clean_since(reported);
    env.report.drop_errors_since(reported);
    (core.map(|c| c.name)).filter(|c| clean && env.decls.has_const(c))
}

/// The pattern of `const` `core`, named by `path` at `span`, at a position of type `ty` (through
/// its borrows): `S-Type` where the types differ, `S-Match` for a `const` no pattern compares or
/// whose value code computes.
pub(super) fn const_pat(
    env: &mut Env,
    core: &str,
    path: &[ast::Ident],
    span: Span,
    ty: Option<&ITy>,
    errors: &mut Vec<PatError>,
) -> Pat {
    // The lookup that records the use, and its import's.
    if let [one] = path {
        env.lookup_in_file(one.span.file, one);
    }
    env.uses.match_const(core);
    let shown = super::resolve::written(path);
    let cty = env.decls.const_ty(core).expect("declared").clone();
    if cty == Ty::Error {
        return Pat::Any(None);
    }
    let want = ITy::from_ty(&cty);
    let at = match ty.map(super::resolve::matched) {
        // A `&[u8]` is matched as the slice it borrows.
        Some(ITy::Slice(t)) if **t == ITy::Fixed(IntTy::U8) => {
            Some(ITy::byte_view(Mutability::Shared))
        }
        Some(ITy::Var(_) | ITy::Error | ITy::Never) | None => None,
        Some(t) => Some(t.clone()),
    };
    if let Some(at) = at
        && !agrees(&at, &want)
    {
        let msg = format!("`{shown}` is a `const` of type `{cty}`, matched against a `{at}`");
        errors.push((SRule::Type, span, msg));
        return Pat::Any(None);
    }
    let mut reader = Reader {
        env,
        span,
        open: Vec::new(),
        parts: 0,
    };
    let why = match reader.konst(core, &want, MAX_DEPTH) {
        Ok(p) => return p,
        Err(Unread::Type(t)) if t == cty => format!(
            "`{shown}` is a `const` of type `{cty}`, and a pattern compares integers, `char`s, `Bool`s, `Str`s, `&[u8]`s, and structs, enums and arrays of those only"
        ),
        Err(Unread::Type(t)) => format!(
            "`{shown}` is a `const` holding a `{t}`, and a pattern compares integers, `char`s, `Bool`s, `Str`s, `&[u8]`s, and structs, enums and arrays of those only"
        ),
        Err(Unread::Runs) => format!(
            "the value of `{shown}` is computed by running code, after its patterns are read: a `const` in a pattern is a literal, operators over literals and such `const`s, or a struct, a variant, a tuple or an array of those"
        ),
        Err(Unread::OwnEq(t)) => {
            let t = env.scope.declared_name(&t);
            format!(
                "`{shown}` holds a `{t}`, whose `Eq` is an impl the program wrote, and a pattern compares the parts of a value, which that impl need not"
            )
        }
        Err(Unread::Large) => format!("`{shown}` holds more than {MAX_PARTS} values"),
    };
    let msg = format!("{why}: test it in a guard, `x if x == {shown}`");
    errors.push((SRule::Match, span, msg));
    Pat::Any(None)
}

/// Whether a value of type `at`, as far as inference has it, may be of `want`.
fn agrees(at: &ITy, want: &ITy) -> bool {
    match (at, want) {
        (ITy::Var(_) | ITy::Error, _) => true,
        (ITy::Named(a, _, xs), ITy::Named(b, _, ys)) => {
            a == b && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| agrees(x, y))
        }
        (ITy::Array(n, x), ITy::Array(m, y)) => n.value() == m.value() && agrees(x, y),
        _ => at == want,
    }
}

/// `ty`, a `const`'s or a part's, which holds nothing inference solves.
fn closed(ty: &ITy) -> Ty {
    let region = |r: &IRegion| match r {
        IRegion::Named(n) => n.clone(),
        IRegion::Var(_) => String::new(),
    };
    match ty.to_ty(&|t| t, &|_| Ok::<_, Infallible>(Ty::Error), &region) {
        Ok(t) => t,
        Err(e) => match e {},
    }
}

/// Whether a pattern compares two values of `ty` by `==` alone.
fn compared(ty: &Ty) -> bool {
    matches!(ty, Ty::Int | Ty::Fixed(_) | Ty::Bool | Ty::Char | Ty::Str)
        || ty.is_byte_view(Mutability::Shared)
}

/// The pattern of a `const`'s value, each of its parts at `span`, the name's in the pattern.
struct Reader<'e> {
    env: &'e mut Env,
    span: Span,
    /// The `const`s of structs, enums and arrays being read, which one of a cycle names.
    open: Vec<String>,
    parts: usize,
}

impl Reader<'_> {
    fn konst(&mut self, core: &str, ty: &ITy, depth: u32) -> Result<Pat, Unread> {
        let cty = self.env.decls.const_ty(core).ok_or(Unread::Runs)?.clone();
        if compared(&cty) {
            let v = value(self.env, core, &mut Vec::new(), depth).ok_or(Unread::Runs)?;
            return self.leaf(v, &cty);
        }
        if !matches!(cty, Ty::Named(..) | Ty::Array(..)) {
            return Err(Unread::Type(cty));
        }
        let init = self.env.decls.const_init(core).ok_or(Unread::Runs)?.clone();
        if self.open.iter().any(|c| c == core) {
            return Err(Unread::Runs);
        }
        self.open.push(core.to_string());
        let p = self.expr(&init.expr, init.head.as_deref(), ty, depth);
        self.open.pop();
        p
    }

    fn leaf(&mut self, v: Value, ty: &Ty) -> Result<Pat, Unread> {
        self.parts += 1;
        let span = self.span;
        Ok(match v {
            Value::Int(v) => {
                let suf = match ty {
                    Ty::Fixed(it) => Some(*it),
                    _ => None,
                };
                int_pat((v, v), suf, span, Some(&ITy::from_ty(ty)), &mut Vec::new())
            }
            Value::Bool(b) => Pat::Bool(b, span),
            Value::Char(c) => {
                let v = i128::from(u32::from(c));
                Pat::Char { lo: v, hi: v, span }
            }
            Value::Str(s) => Pat::Str {
                value: Rc::from(s.as_bytes()),
                bytes: false,
                span,
            },
            Value::Bytes(b) => Pat::Str {
                value: Rc::from(b),
                bytes: true,
                span,
            },
        })
    }

    /// `e`, of type `ty`, in an initialiser in an `impl` of `head`.
    fn expr(
        &mut self,
        e: &ast::Expr,
        head: Option<&str>,
        ty: &ITy,
        depth: u32,
    ) -> Result<Pat, Unread> {
        let depth = depth.checked_sub(1).ok_or(Unread::Runs)?;
        if self.parts > MAX_PARTS {
            return Err(Unread::Large);
        }
        let plain = closed(ty);
        if compared(&plain) {
            let v = eval(self.env, e, (head, &plain), &mut Vec::new(), depth);
            return self.leaf(v.ok_or(Unread::Runs)?, &plain);
        }
        if !matches!(ty, ITy::Named(..) | ITy::Array(..)) {
            return Err(Unread::Type(plain));
        }
        let path = match &e.kind {
            ast::ExprKind::Name(id) => Some(std::slice::from_ref(id)),
            ast::ExprKind::Path(p) => Some(p.as_slice()),
            _ => None,
        };
        if let Some(core) = path.and_then(|p| const_at(self.env, p, head)) {
            return self.konst(&core, ty, depth);
        }
        self.parts += 1;
        // The pattern `e` is written as, of parts `_`, resolves its names; the parts follow.
        let any = ast::Pattern::Wildcard(e.span);
        let anys = |es: &[ast::Expr]| vec![any.clone(); es.len()];
        let variant = |path: &[ast::Ident], args| ast::Pattern::Variant {
            path: path.to_vec(),
            args,
            span: e.span,
        };
        let (shallow, parts): (ast::Pattern, Vec<(Option<&str>, &ast::Expr)>) = match &e.kind {
            ast::ExprKind::Name(id) => (variant(std::slice::from_ref(id), None), Vec::new()),
            ast::ExprKind::Path(p) => (variant(p, None), Vec::new()),
            ast::ExprKind::Call { callee, args, .. } => {
                let path = match &callee.kind {
                    ast::ExprKind::Name(id) => std::slice::from_ref(id),
                    ast::ExprKind::Path(p) => p.as_slice(),
                    _ => return Err(Unread::Runs),
                };
                let parts = args.iter().map(|a| (None, a)).collect();
                (variant(path, Some(anys(args))), parts)
            }
            ast::ExprKind::StructLit { path, init, .. } if init.base.is_none() => {
                let p = ast::Pattern::Struct {
                    path: path.clone(),
                    fields: (init.fields.iter())
                        .map(|f| (f.name.clone(), any.clone()))
                        .collect(),
                    rest: false,
                    span: e.span,
                };
                let parts = (init.fields.iter())
                    .map(|f| (Some(f.name.name.as_str()), &f.value))
                    .collect();
                (p, parts)
            }
            ast::ExprKind::Tuple(es) => {
                let parts = es.iter().map(|x| (None, x)).collect();
                (ast::Pattern::Tuple(anys(es), e.span), parts)
            }
            ast::ExprKind::ArrayList(es) => {
                let parts = es.iter().map(|x| (None, x)).collect();
                (ast::Pattern::Array(anys(es), e.span), parts)
            }
            _ => return Err(Unread::Runs),
        };
        let reported = self.env.report.mark();
        let mut errors = Vec::new();
        let p = resolve_inner(self.env, &shallow, head, Some(ty), &mut errors);
        let clean = errors.is_empty() && self.env.report.clean_since(reported);
        self.env.report.drop_errors_since(reported);
        if !clean {
            return Err(Unread::Runs);
        }
        let at = |s: &mut Self,
                  names: &[String],
                  tys: Vec<Option<ITy>>|
         -> Result<Vec<Rc<Pat>>, Unread> {
            let mut out: Vec<Option<Rc<Pat>>> = vec![None; tys.len()];
            for (k, (name, x)) in parts.iter().enumerate() {
                let i = match name {
                    Some(n) => names.iter().position(|f| f == n),
                    None => Some(k),
                };
                let ty = i.and_then(|i| Some((i, tys.get(i)?.as_ref()?)));
                let (i, ty) = ty.ok_or(Unread::Runs)?;
                out[i] = Some(Rc::new(s.expr(x, head, ty, depth)?));
            }
            out.into_iter().collect::<Option<_>>().ok_or(Unread::Runs)
        };
        let span = self.span;
        Ok(match p {
            Pat::Struct {
                st,
                written,
                fields,
                ..
            } => {
                self.structural(&st)?;
                let tys = struct_fields(self.env, &st, ty);
                let args = at(self, &fields, tys)?;
                Pat::Struct {
                    st,
                    written,
                    span,
                    fields,
                    args,
                }
            }
            Pat::Ctor { en, variant, .. } => {
                self.structural(&en)?;
                let (names, tys) = payload_of(self.env, &en, &variant, Some(ty));
                let args = at(self, &names, tys)?;
                Pat::Ctor {
                    en,
                    variant,
                    span,
                    args,
                }
            }
            Pat::Array { .. } => {
                let ITy::Array(_, elem) = ty else {
                    return Err(Unread::Runs);
                };
                let tys = vec![Some((**elem).clone()); parts.len()];
                let args = at(self, &[], tys)?;
                Pat::Array { span, args }
            }
            _ => return Err(Unread::Runs),
        })
    }

    /// Refuses the struct or enum `core` where an `impl Eq` other than `DeriveEq` is written
    /// for it.
    fn structural(&self, core: &str) -> Result<(), Unread> {
        let head = Head::Named(core.to_string());
        let own = (self.env.decls.impls_of(EQ).into_iter())
            .flat_map(|i| i.candidates(Some(&head)))
            .any(|i| {
                matches!(&i.target_ty, Ty::Named(n, ..) if &**n == core)
                    && !i.handler_name.starts_with(DERIVE_EQ)
                    && !self.env.scope.in_std(i.span.file)
            });
        match own {
            true => Err(Unread::OwnEq(core.to_string())),
            false => Ok(()),
        }
    }
}

/// `const` `core`'s value as its initialiser writes it, within its type, read once for every
/// pattern and `const` naming it; `open` are the `const`s being read, which one of a cycle names.
fn value(env: &mut Env, core: &str, open: &mut Vec<String>, depth: u32) -> Option<Value> {
    let init = env.decls.const_init(core)?.clone();
    if let Some(v) = init.value.get() {
        return v.clone();
    }
    if open.iter().any(|c| c == core) {
        return None;
    }
    let ty = env.decls.const_ty(core)?.clone();
    open.push(core.to_string());
    let v = eval(env, &init.expr, (init.head.as_deref(), &ty), open, depth);
    open.pop();
    init.value.get_or_init(|| v).clone()
}

/// Whether `v` lies in `ty`, or `ty` is no integer type.
fn fits(ty: &Ty, v: i128) -> bool {
    match ty {
        Ty::Int => i64::try_from(v).is_ok(),
        Ty::Fixed(it) => (it.min_val()..=it.max_val()).contains(&v),
        _ => false,
    }
}

/// `v` wrapped to integer type `ty`.
fn wrap(ty: &Ty, v: i128) -> Option<i128> {
    match ty {
        Ty::Int => Some(i128::from(v as i64)),
        Ty::Fixed(it) => Some(it.wrap(v)),
        _ => None,
    }
}

/// `e`, read in an initialiser of type `ty` in an `impl` of `head`; `None` where running code is
/// what computes it, a trap included.
fn eval(
    env: &mut Env,
    e: &ast::Expr,
    (head, ty): (Option<&str>, &Ty),
    open: &mut Vec<String>,
    depth: u32,
) -> Option<Value> {
    let depth = depth.checked_sub(1)?;
    let int = |v: i128| fits(ty, v).then_some(Value::Int(v));
    match &e.kind {
        ast::ExprKind::Int(n, _) => int(i128::from(*n)),
        ast::ExprKind::Byte(b) => int(i128::from(*b)),
        ast::ExprKind::Bool(b) => Some(Value::Bool(*b)),
        ast::ExprKind::Char(c) => Some(Value::Char(*c)),
        ast::ExprKind::Str(s) => Some(Value::Str(s.clone())),
        ast::ExprKind::ByteStr(b) => Some(Value::Bytes(b.clone())),
        ast::ExprKind::Name(id) => {
            let core = const_at(env, std::slice::from_ref(id), head)?;
            value(env, &core, open, depth)
        }
        ast::ExprKind::Path(path) => {
            // `u8::MAX`: a pointer-sized one is the target's.
            if let [t, bound] = path.as_slice()
                && let Some(it) = IntTy::from_name(&t.name)
                && !matches!(it, IntTy::Isize | IntTy::Usize)
            {
                match bound.name.as_str() {
                    "MIN" => return int(it.min_val()),
                    "MAX" => return int(it.max_val()),
                    "BITS" => return int(i128::from(it.bits())),
                    _ => {}
                }
            }
            let core = const_at(env, path, head)?;
            value(env, &core, open, depth)
        }
        ast::ExprKind::Unary(UnOp::Neg, x) => {
            // `-128`'s operand is past `i8`.
            if let ast::ExprKind::Int(n, _) = &x.kind {
                return int(-i128::from(*n));
            }
            match eval(env, x, (head, ty), open, depth)? {
                Value::Int(v) => int(-v),
                _ => None,
            }
        }
        ast::ExprKind::Unary(UnOp::Not, x) => match eval(env, x, (head, ty), open, depth)? {
            Value::Bool(b) => Some(Value::Bool(!b)),
            Value::Int(v) => Some(Value::Int(wrap(ty, !v)?)),
            _ => None,
        },
        ast::ExprKind::Binary(op, a, b) => {
            let (a, b) = (
                eval(env, a, (head, ty), open, depth)?,
                eval(env, b, (head, ty), open, depth)?,
            );
            let (a, b) = match (op, a, b) {
                (BinOp::And, Value::Bool(a), Value::Bool(b)) => return Some(Value::Bool(a && b)),
                (BinOp::Or, Value::Bool(a), Value::Bool(b)) => return Some(Value::Bool(a || b)),
                (_, Value::Int(a), Value::Int(b)) => (a, b),
                _ => return None,
            };
            let amount = || u32::try_from(b).ok().filter(|b| i128::from(*b) < bits(ty));
            match op {
                BinOp::Add => int(a + b),
                BinOp::Sub => int(a - b),
                BinOp::Mul => int(a.checked_mul(b)?),
                BinOp::Div => int(a.checked_div(b)?),
                BinOp::Rem => int(a.checked_rem(b)?),
                BinOp::WrapAdd => Some(Value::Int(wrap(ty, a + b)?)),
                BinOp::WrapSub => Some(Value::Int(wrap(ty, a - b)?)),
                BinOp::BitAnd => int(a & b),
                BinOp::BitOr => int(a | b),
                BinOp::BitXor => int(a ^ b),
                BinOp::Shl => Some(Value::Int(wrap(ty, a << amount()?)?)),
                BinOp::Shr => int(a >> amount()?),
                BinOp::WrapMul
                | BinOp::SatAdd
                | BinOp::SatSub
                | BinOp::SatMul
                | BinOp::Lt
                | BinOp::Gt
                | BinOp::Le
                | BinOp::Ge
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::And
                | BinOp::Or => None,
            }
        }
        _ => None,
    }
}

/// The width of integer type `ty`.
fn bits(ty: &Ty) -> i128 {
    match ty {
        Ty::Fixed(it) => i128::from(it.bits()),
        _ => 64,
    }
}
