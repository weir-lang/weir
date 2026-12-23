//! A `const` named in a pattern (surface.md §5 "Patterns"): the literal pattern of its value,
//! which coverage and the decision tree need before any code runs. The value is read off the
//! initialiser: a literal, another such `const`, or operators over them.

use std::rc::Rc;

use super::super::super::SRule;
use super::super::super::read::ast::{self, BinOp, UnOp};
use super::super::env::Env;
use super::super::ity::ITy;
use super::resolve::int_pat;
use super::{Pat, PatError};
use crate::syntax::{IntTy, Mutability, Span, Ty};

/// How many `const`s and operators deep a value is read: what a chain of `const`s may nest
/// beyond the parser's limit on one initialiser.
const MAX_DEPTH: u32 = 1 << 14;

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
    let guard = format!("test it in a guard, `x if x == {shown}`");
    let compared = matches!(cty, Ty::Int | Ty::Fixed(_) | Ty::Bool | Ty::Char | Ty::Str)
        || cty.is_byte_view(Mutability::Shared);
    if !compared {
        let msg = format!(
            "`{shown}` is a `const` of type `{cty}`, and a pattern compares integers, `char`s, `Bool`s, `Str`s and `&[u8]`s only: {guard}"
        );
        errors.push((SRule::Match, span, msg));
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
        && at != want
    {
        let msg = format!("`{shown}` is a `const` of type `{cty}`, matched against a `{at}`");
        errors.push((SRule::Type, span, msg));
        return Pat::Any(None);
    }
    match value(env, core, &mut Vec::new(), MAX_DEPTH) {
        Some(Value::Int(v)) => {
            let suf = match cty {
                Ty::Fixed(it) => Some(it),
                _ => None,
            };
            int_pat((v, v), suf, span, Some(&want), errors)
        }
        Some(Value::Bool(b)) => Pat::Bool(b, span),
        Some(Value::Char(c)) => {
            let v = i128::from(u32::from(c));
            Pat::Char { lo: v, hi: v, span }
        }
        Some(Value::Str(s)) => Pat::Str {
            value: Rc::from(s.as_bytes()),
            bytes: false,
            span,
        },
        Some(Value::Bytes(b)) => Pat::Str {
            value: Rc::from(b),
            bytes: true,
            span,
        },
        None => {
            let msg = format!(
                "the value of `{shown}` is computed by running code, after its patterns are read: a `const` in a pattern is a literal, or operators over literals and such `const`s: {guard}"
            );
            errors.push((SRule::Match, span, msg));
            Pat::Any(None)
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
