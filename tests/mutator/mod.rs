//! AST mutation operators over the repository's programs, and delta debugging built on their
//! walks. `tests/mutate.rs` fuzzes the checker with them, `tests/incremental.rs` edits with
//! them, and `tests/generate.rs` minimises its failures with `minimise`.
//!
//! Every operator is a small, local edit of the user file's items: statement moves into
//! guards, closures, spawned tasks and handler `finally`s, aliasing and writes between uses,
//! tasks writing what later code borrows, calls handed `&mut` of a buffer between
//! an element borrow of it and its use, stores moved into a fresh helper or turned into
//! `replace`, owner places overwritten with another owner, declaration attributes and bounds
//! (`keep` on op parameters, `mut` on handler fields, `align(N)` on structs and enums),
//! capture-introducing renames, carriers (`carry`: a local or a parameter put in a struct, an array, a
//! `Buf`, …), and splices from another seed. Operators are untyped: they edit
//! by name, and the checker is the filter. Each operator reports whether the program had a site
//! for it.
#![allow(dead_code)] // each test crate uses a subset

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;
use std::sync::OnceLock;

use weir::syntax::{
    Align, BinOp, Block, BlockId, BoundAttr, BoundExpr, BoundNames, BoundOptIn, BoundRowAtom,
    BoundTerm, Builtin, CapArg, CapArgKind, CapParam, Child, ChildMut, ConstDecl, Count, Destr,
    Dispatch, EffectDecl, EnumDecl, Expr, ExprId, ExprKind, ExternDecl, FileId, FloatTy, FnDecl,
    FnTy, GenOp, Guard, HandlerDecl, ItemId, Kind, LimitItem, LoopDomain, MatchMode, Mutability,
    Param, ParamSort, Policy, Program, Recv, ReflectQuery, RegionClass, Span, Stmt, StructDecl, Ty,
    TypeBoundDecl, TypeParam,
};

use crate::common::user;
use crate::common::walk;

pub mod carry;

/// One splitmix64 stream per mutant, so a mutant depends only on (seed, index).
pub use crate::common::Rng;

// ---------------------------------------------------------------- construction

fn ex(kind: ExprKind) -> Expr {
    Expr {
        kind,
        span: Span::default(),
        id: ExprId::default(),
    }
}

fn blk(stmts: Vec<Stmt>, tail: Option<Expr>) -> Block {
    Block {
        stmts,
        tail: tail.map(Box::new),
        span: Span::default(),
        end: Span::default(),
        id: BlockId::default(),
    }
}

fn var(n: &str) -> Expr {
    ex(ExprKind::Var(n.to_string()))
}

fn call0(callee: &str) -> Expr {
    ex(ExprKind::Call {
        callee: callee.to_string(),
        targs: vec![],
        caps: vec![],
        args: vec![],
    })
}

fn let_stmt(name: &str, init: Expr) -> Stmt {
    Stmt::Let {
        name: name.to_string(),
        ty: None,
        ty_span: Span::default(),
        init,
        span: Span::default(),
    }
}

/// `|| -> Unit { s; }`
fn thunk(s: Stmt) -> Expr {
    ex(ExprKind::Closure {
        rparams: vec![],
        caps: vec![],
        params: vec![],
        ret: Ty::Unit,
        body: blk(vec![s], None),
        moves: vec![],
    })
}

fn stmt_expr(s: &Stmt) -> &Expr {
    match s {
        Stmt::Let { init, .. } => init,
        Stmt::Expr(e) => e,
    }
}

fn stmt_expr_mut(s: &mut Stmt) -> &mut Expr {
    match s {
        Stmt::Let { init, .. } => init,
        Stmt::Expr(e) => e,
    }
}

fn is_coin(callee: &str) -> bool {
    Builtin::from_name(callee) == Some(Builtin::Coin)
}

// ---------------------------------------------------------------- program facts

/// The namespaces of item and variant names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ns {
    Type,
    Variant,
    /// Functions and externs.
    Fn,
    Handler,
    Effect,
    Const,
    Alias,
}

/// Facts about the whole program (prelude included) the operators consult by name.
struct Cx {
    handler_effect: BTreeMap<String, String>,
    effect_ops: BTreeMap<String, Vec<String>>,
    /// Per effect, its ops whose only parameter is a `fn() -> Unit` (spawn-like).
    thunk_ops: BTreeMap<String, Vec<String>>,
    /// Item and variant names, by namespace, prelude included.
    items: BTreeMap<Ns, Vec<String>>,
    /// Result types of non-generic functions.
    fn_ret: BTreeMap<String, Ty>,
    /// Field types of non-generic, unhomed structs.
    fields: BTreeMap<String, Vec<(String, Ty)>>,
    /// Variant → its enum and whether the enum is generic, for unhomed enums.
    variant_enum: BTreeMap<String, (String, bool)>,
    /// Functions whose result is declared to borrow an element range of a parameter's storage
    /// (`-> &{v[i]} T`, R-Disjoint), prelude included.
    lenders: BTreeMap<String, Lender>,
    /// Per named type, the functions taking an `&mut` of it, prelude included.
    writers: BTreeMap<String, Vec<Writer>>,
}

/// A function lending elements of its parameter `param`'s storage, a borrow of `storage`.
struct Lender {
    param: usize,
    storage: String,
    tparams: usize,
}

/// A function taking an `&mut` of a named type as its parameter `param`.
struct Writer {
    name: String,
    param: usize,
    arity: usize,
    caps: usize,
    tparams: usize,
}

impl Cx {
    fn new(p: &Program) -> Cx {
        let handler_effect = (p.handlers.iter())
            .map(|h| (h.name.clone(), h.effect.clone()))
            .collect();
        let effect_ops = (p.effects.iter())
            .map(|e| {
                (
                    e.name.clone(),
                    e.ops.iter().map(|o| o.name.clone()).collect(),
                )
            })
            .collect();
        let thunk_ops = (p.effects.iter())
            .map(|e| {
                let ops = (e.ops.iter())
                    .filter(|o| {
                        matches!(o.params.as_slice(),
                            [p] if matches!(&p.ty, Ty::Fn(f) if f.params.is_empty() && f.ret == Ty::Unit))
                    })
                    .map(|o| o.name.clone())
                    .collect();
                (e.name.clone(), ops)
            })
            .collect();
        let mut items: BTreeMap<Ns, Vec<String>> = BTreeMap::new();
        let mut add = |k: Ns, n: &str| items.entry(k).or_default().push(n.to_string());
        p.structs.iter().for_each(|s| add(Ns::Type, &s.name));
        for e in &p.enums {
            add(Ns::Type, &e.name);
            e.variants.iter().for_each(|v| add(Ns::Variant, &v.name));
        }
        p.fns.iter().for_each(|f| add(Ns::Fn, &f.name));
        p.externs.iter().for_each(|x| add(Ns::Fn, &x.name));
        p.handlers.iter().for_each(|h| add(Ns::Handler, &h.name));
        p.effects.iter().for_each(|e| add(Ns::Effect, &e.name));
        p.consts.iter().for_each(|c| add(Ns::Const, &c.name));
        p.limits.iter().for_each(|a| add(Ns::Alias, &a.name));
        let homed = |t: &Ty| {
            let mut rs = Vec::new();
            t.regions(&mut rs);
            rs.iter().any(|r| r == "home")
        };
        let fn_ret = (p.fns.iter())
            .filter(|f| f.tparams.is_empty())
            .map(|f| (f.name.clone(), f.ret.clone()))
            .collect();
        // Handler state is `self` in clauses and `finally`, keyed like a struct.
        let fields = (p.structs.iter())
            .filter(|s| s.tparams.is_empty() && !s.fields.iter().any(|f| homed(&f.ty)))
            .map(|s| (&s.name, &s.fields))
            .chain(
                (p.handlers.iter().filter(|h| h.tparams.is_empty())).map(|h| (&h.name, &h.fields)),
            )
            .map(|(n, fs)| {
                let fs = fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                (n.clone(), fs)
            })
            .collect();
        let mut variant_enum = BTreeMap::new();
        for e in &p.enums {
            if e.variants
                .iter()
                .any(|v| v.fields.iter().any(|(t, _)| homed(t)))
            {
                continue;
            }
            for v in &e.variants {
                variant_enum.insert(v.name.clone(), (e.name.clone(), !e.tparams.is_empty()));
            }
        }
        let mut lenders = BTreeMap::new();
        let mut writers: BTreeMap<String, Vec<Writer>> = BTreeMap::new();
        for f in &p.fns {
            let tparams = TypeParam::types(&f.tparams).count();
            let pointee = |t: &Ty| match t {
                Ty::Borrow(_, u, _) => match &**u {
                    Ty::Named(n, ..) => Some(n.to_string()),
                    _ => None,
                },
                _ => None,
            };
            if let Ty::Borrow(_, _, Some(paths)) = &f.ret
                && let Some(path) = paths.iter().find(|o| o.range.is_some())
                && let Some(param) = f
                    .params
                    .iter()
                    .position(|q| path.path.first() == Some(&q.name))
                && let Some(storage) = pointee(&f.params[param].ty)
            {
                lenders.insert(
                    f.name.clone(),
                    Lender {
                        param,
                        storage,
                        tparams,
                    },
                );
            }
            for (param, q) in f.params.iter().enumerate() {
                if let Ty::Borrow(Mutability::Mut, ..) = &q.ty
                    && let Some(n) = pointee(&q.ty)
                {
                    writers.entry(n).or_default().push(Writer {
                        name: f.name.clone(),
                        param,
                        arity: f.params.len(),
                        caps: f.caps.len(),
                        tparams,
                    });
                }
            }
        }
        Cx {
            handler_effect,
            effect_ops,
            thunk_ops,
            items,
            fn_ret,
            fields,
            variant_enum,
            lenders,
            writers,
        }
    }

    fn item_names(&self) -> impl Iterator<Item = &String> {
        self.items.values().flatten()
    }

    fn struct_ty(&self, n: &str) -> Option<Ty> {
        self.fields
            .contains_key(n)
            .then(|| Ty::Named(n.into(), None, vec![]))
    }

    /// The enum type a variant constructor builds, when its type arguments are written.
    fn variant_ty(&self, v: &str, targs: &[(Ty, Span)]) -> Option<Ty> {
        let (e, generic) = self.variant_enum.get(v)?;
        (*generic != targs.is_empty()).then(|| {
            Ty::Named(
                e.as_str().into(),
                None,
                targs.iter().map(|(t, _)| t.clone()).collect(),
            )
        })
    }
}

/// `f` on `p` with `p`'s facts.
fn with_cx<R>(p: &mut Program, f: impl FnOnce(&mut Program, &Cx) -> R) -> R {
    let cx = Cx::new(p);
    f(p, &cx)
}

/// What a name in scope holds.
#[derive(Clone, Debug)]
enum Holds {
    /// A value, with its type when the syntax shows it (a declaration, or an initialiser whose
    /// type is evident).
    Value(Option<Ty>),
    /// A capability, with its effect when the syntax shows it.
    Cap(Option<String>),
}

/// A name in scope.
#[derive(Clone, Debug)]
struct Bind {
    name: String,
    holds: Holds,
}

impl Bind {
    fn is_cap(&self) -> bool {
        matches!(self.holds, Holds::Cap(_))
    }

    fn value_ty(&self) -> Option<&Ty> {
        match &self.holds {
            Holds::Value(t) => t.as_ref(),
            Holds::Cap(_) => None,
        }
    }

    /// Both hold known and equal types, or capabilities of one known effect.
    fn alike(&self, o: &Bind) -> bool {
        match (&self.holds, &o.holds) {
            (Holds::Value(Some(a)), Holds::Value(Some(b))) => a == b,
            (Holds::Cap(Some(a)), Holds::Cap(Some(b))) => a == b,
            _ => false,
        }
    }
}

fn val(n: &str) -> Bind {
    Bind {
        name: n.to_string(),
        holds: Holds::Value(None),
    }
}

fn typed(n: &str, ty: Option<Ty>) -> Bind {
    Bind {
        name: n.to_string(),
        holds: Holds::Value(ty),
    }
}

fn capb(n: &str, effect: Option<&str>) -> Bind {
    Bind {
        name: n.to_string(),
        holds: Holds::Cap(effect.map(str::to_string)),
    }
}

fn cap_binds(cs: &[CapParam]) -> Vec<Bind> {
    cs.iter().map(|c| capb(&c.name, Some(&c.effect))).collect()
}

fn lookup<'a>(env: &'a [Bind], n: &str) -> Option<&'a Bind> {
    env.iter().rev().find(|b| b.name == n)
}

/// The type of `e` where the syntax makes it evident; `None` otherwise.
fn shallow_ty(e: &Expr, env: &[Bind], cx: &Cx) -> Option<Ty> {
    use ExprKind as K;
    let ty = |e: &Expr| shallow_ty(e, env, cx);
    Some(match &e.kind {
        K::Unit => Ty::Unit,
        K::Int(_) => Ty::Int,
        K::IntLit(_, Some(t)) => Ty::Fixed(*t),
        K::FloatLit(_, Some(t)) => Ty::Float(*t),
        K::Bool(_) => Ty::Bool,
        K::Str(_) => Ty::Str,
        K::Var(n) => match lookup(env, n) {
            Some(b) => b.value_ty()?.clone(),
            None => cx.variant_ty(n, &[])?,
        },
        K::Borrow(m, x) => Ty::Borrow(*m, Box::new(ty(x)?), None),
        K::Deref(x, _) => match ty(x)? {
            Ty::Borrow(_, t, _)
            | Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Gen(_, t) => *t,
            _ => return None,
        },
        K::Field(x, f) => {
            let mut t = ty(x)?;
            while let Ty::Borrow(_, u, _) | Ty::Boxed(_, u) | Ty::RRef(_, u) | Ty::Rc(_, _, u) = t {
                t = *u;
            }
            let Ty::Named(s, None, args) = t else {
                return None;
            };
            if !args.is_empty() {
                return None;
            }
            cx.fields
                .get(s.as_str())?
                .iter()
                .find(|(n, _)| n == f)?
                .1
                .clone()
        }
        K::StructLit(n, targs, _) if targs.is_empty() => cx.struct_ty(n)?,
        K::Call {
            callee,
            targs,
            args,
            ..
        } => match (Builtin::from_name(callee), args.as_slice()) {
            (Some(Builtin::Coin), _) => Ty::Bool,
            (
                Some(Builtin::AllocRef),
                [
                    Expr {
                        kind: K::Var(r), ..
                    },
                    x,
                ],
            ) => Ty::RRef(r.clone(), Box::new(ty(x)?)),
            (
                Some(Builtin::Gen(GenOp::New)),
                [
                    Expr {
                        kind: K::Var(r), ..
                    },
                    x,
                ],
            ) => Ty::Gen(r.clone(), Box::new(ty(x)?)),
            // The mutator does not track capability regions: `rc`'s is the inferred one.
            (Some(Builtin::Rc(c)), [x]) => Ty::Rc(c, "_".into(), Box::new(ty(x)?)),
            // A new owner is unbranded: the `let` binding it brands it with a fresh region.
            (Some(Builtin::Arena), _) => Ty::Owner(RegionClass::Arena, None, vec![]),
            (Some(Builtin::TrackedArena), _) => Ty::Owner(RegionClass::Tracked, None, vec![]),
            (Some(Builtin::Pool), _) => Ty::Owner(RegionClass::Pool, None, vec![]),
            _ => match cx.variant_ty(callee, targs) {
                Some(t) => t,
                None => cx.fn_ret.get(callee)?.clone(),
            },
        },
        K::Binary(op, a, _) => match op {
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq => Ty::Bool,
            _ => ty(a)?,
        },
        _ => return None,
    })
}

/// The binding a `let` adds to `env`.
fn let_bind(name: &str, ty: &Option<Ty>, init: &Expr, env: &[Bind], cx: &Cx) -> Bind {
    typed(name, ty.clone().or_else(|| shallow_ty(init, env, cx)))
}

/// Extends `env` with the `let`s of `b` before unit `i`.
fn extend_lets(env: &mut Vec<Bind>, b: &Block, i: usize, cx: &Cx) {
    for s in &b.stmts[..i.min(b.stmts.len())] {
        if let Stmt::Let { name, ty, init, .. } = s {
            let bind = let_bind(name, ty, init, env, cx);
            env.push(bind);
        }
    }
}

/// The value names in scope, each once, innermost first.
fn values(env: &[Bind]) -> Vec<String> {
    let mut seen = BTreeSet::new();
    (env.iter().rev())
        .filter(|b| !b.is_cap() && seen.insert(b.name.as_str()))
        .map(|b| b.name.clone())
        .collect()
}

// ---------------------------------------------------------------- items

/// One item, mutably.
enum ItemMut<'a> {
    Fn(&'a mut FnDecl),
    Struct(&'a mut StructDecl),
    Enum(&'a mut EnumDecl),
    Effect(&'a mut EffectDecl),
    Handler(&'a mut HandlerDecl),
    Extern(&'a mut ExternDecl),
    Const(&'a mut ConstDecl),
    Alias(&'a mut LimitItem),
}

/// An owned item of a donor seed.
#[derive(Clone)]
enum Item {
    Fn(FnDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Effect(EffectDecl),
    Handler(HandlerDecl),
    Extern(ExternDecl),
    Const(ConstDecl),
    Alias(LimitItem),
}

/// The user file's items, in one fixed order.
fn user_items(p: &mut Program) -> Vec<ItemMut<'_>> {
    let mut out = Vec::new();
    out.extend(p.fns.iter_mut().filter(|d| user(d.span)).map(ItemMut::Fn));
    out.extend((p.structs.iter_mut().filter(|d| user(d.span))).map(ItemMut::Struct));
    out.extend((p.enums.iter_mut().filter(|d| user(d.span))).map(ItemMut::Enum));
    out.extend((p.effects.iter_mut().filter(|d| user(d.span))).map(ItemMut::Effect));
    out.extend((p.handlers.iter_mut().filter(|d| user(d.span))).map(ItemMut::Handler));
    out.extend((p.externs.iter_mut().filter(|d| user(d.span))).map(ItemMut::Extern));
    out.extend((p.consts.iter_mut().filter(|d| user(d.span))).map(ItemMut::Const));
    out.extend((p.limits.iter_mut().filter(|d| user(d.span))).map(ItemMut::Alias));
    out
}

/// Drops the item at `span`.
fn remove_item(p: &mut Program, span: Span) {
    p.fns.retain(|d| d.span != span);
    p.structs.retain(|d| d.span != span);
    p.enums.retain(|d| d.span != span);
    p.effects.retain(|d| d.span != span);
    p.handlers.retain(|d| d.span != span);
    p.externs.retain(|d| d.span != span);
    p.consts.retain(|d| d.span != span);
    p.limits.retain(|d| d.span != span);
}

impl ItemMut<'_> {
    fn span(&self) -> Span {
        match self {
            ItemMut::Fn(d) => d.span,
            ItemMut::Struct(d) => d.span,
            ItemMut::Enum(d) => d.span,
            ItemMut::Effect(d) => d.span,
            ItemMut::Handler(d) => d.span,
            ItemMut::Extern(d) => d.span,
            ItemMut::Const(d) => d.span,
            ItemMut::Alias(d) => d.span,
        }
    }

    fn span_mut(&mut self) -> &mut Span {
        match self {
            ItemMut::Fn(d) => &mut d.span,
            ItemMut::Struct(d) => &mut d.span,
            ItemMut::Enum(d) => &mut d.span,
            ItemMut::Effect(d) => &mut d.span,
            ItemMut::Handler(d) => &mut d.span,
            ItemMut::Extern(d) => &mut d.span,
            ItemMut::Const(d) => &mut d.span,
            ItemMut::Alias(d) => &mut d.span,
        }
    }

    /// The names it declares (an enum's variants too), by namespace.
    fn names(&self) -> Vec<(Ns, &str)> {
        match self {
            ItemMut::Fn(d) => vec![(Ns::Fn, &d.name)],
            ItemMut::Struct(d) => vec![(Ns::Type, &d.name)],
            ItemMut::Enum(d) => std::iter::once((Ns::Type, d.name.as_str()))
                .chain(d.variants.iter().map(|v| (Ns::Variant, v.name.as_str())))
                .collect(),
            ItemMut::Effect(d) => vec![(Ns::Effect, &d.name)],
            ItemMut::Handler(d) => vec![(Ns::Handler, &d.name)],
            ItemMut::Extern(d) => vec![(Ns::Fn, &d.name)],
            ItemMut::Const(d) => vec![(Ns::Const, &d.name)],
            ItemMut::Alias(d) => vec![(Ns::Alias, &d.name)],
        }
    }

    fn is_main(&self) -> bool {
        matches!(self, ItemMut::Fn(f) if f.name == "main")
    }

    fn tparams(&mut self) -> Option<&mut Vec<TypeParam>> {
        match self {
            ItemMut::Fn(f) => Some(&mut f.tparams),
            ItemMut::Struct(s) => Some(&mut s.tparams),
            ItemMut::Enum(e) => Some(&mut e.tparams),
            ItemMut::Effect(e) => Some(&mut e.tparams),
            ItemMut::Handler(h) => Some(&mut h.tparams),
            ItemMut::Extern(_) | ItemMut::Const(_) | ItemMut::Alias(_) => None,
        }
    }

    fn cloned(&self) -> Item {
        match self {
            ItemMut::Fn(d) => Item::Fn((**d).clone()),
            ItemMut::Struct(d) => Item::Struct((**d).clone()),
            ItemMut::Enum(d) => Item::Enum((**d).clone()),
            ItemMut::Effect(d) => Item::Effect((**d).clone()),
            ItemMut::Handler(d) => Item::Handler((**d).clone()),
            ItemMut::Extern(d) => Item::Extern((**d).clone()),
            ItemMut::Const(d) => Item::Const((**d).clone()),
            ItemMut::Alias(d) => Item::Alias((**d).clone()),
        }
    }
}

impl Item {
    fn as_mut(&mut self) -> ItemMut<'_> {
        match self {
            Item::Fn(d) => ItemMut::Fn(d),
            Item::Struct(d) => ItemMut::Struct(d),
            Item::Enum(d) => ItemMut::Enum(d),
            Item::Effect(d) => ItemMut::Effect(d),
            Item::Handler(d) => ItemMut::Handler(d),
            Item::Extern(d) => ItemMut::Extern(d),
            Item::Const(d) => ItemMut::Const(d),
            Item::Alias(d) => ItemMut::Alias(d),
        }
    }

    fn push_into(self, p: &mut Program) {
        match self {
            Item::Fn(d) => p.fns.push(d),
            Item::Struct(d) => p.structs.push(d),
            Item::Enum(d) => p.enums.push(d),
            Item::Effect(d) => p.effects.push(d),
            Item::Handler(d) => p.handlers.push(d),
            Item::Extern(d) => p.externs.push(d),
            Item::Const(d) => p.consts.push(d),
            Item::Alias(d) => p.limits.push(d),
        }
    }
}

/// The user file's `main`.
pub fn main_fn(p: &Program) -> Option<&FnDecl> {
    (p.fns.iter()).find(|f| user(f.span) && f.name == "main")
}

fn main_fn_mut(p: &mut Program) -> Option<&mut FnDecl> {
    (p.fns.iter_mut()).find(|f| user(f.span) && f.name == "main")
}

// ---------------------------------------------------------------- walking

type VisitFn<'f> = dyn FnMut(ChildMut<'_>, &[Bind]) -> bool + 'f;

/// Pre-order walk of the user file's blocks and expressions with the names in scope; the
/// callback returns `true` to stop. Children in `common::walk`'s order.
struct Walk<'a, 'f> {
    cx: &'a Cx,
    env: Vec<Bind>,
    f: &'a mut VisitFn<'f>,
    stop: bool,
}

impl Walk<'_, '_> {
    fn block(&mut self, b: &mut Block) {
        if self.stop {
            return;
        }
        if (self.f)(ChildMut::Block(b), &self.env) {
            self.stop = true;
            return;
        }
        let mark = self.env.len();
        for s in &mut b.stmts {
            match s {
                Stmt::Let { name, ty, init, .. } => {
                    self.expr(init);
                    let bind = let_bind(name, ty, init, &self.env, self.cx);
                    self.env.push(bind);
                }
                Stmt::Expr(e) => self.expr(e),
            }
        }
        if let Some(t) = &mut b.tail {
            self.expr(t);
        }
        self.env.truncate(mark);
    }

    fn scoped(&mut self, binds: Vec<Bind>, b: &mut Block) {
        let mark = self.env.len();
        self.env.extend(binds);
        self.block(b);
        self.env.truncate(mark);
    }

    fn expr(&mut self, e: &mut Expr) {
        if self.stop {
            return;
        }
        if (self.f)(ChildMut::Expr(e), &self.env) {
            self.stop = true;
            return;
        }
        use ExprKind as K;
        match &mut e.kind {
            K::Unit
            | K::Int(_)
            | K::IntLit(..)
            | K::FloatLit(..)
            | K::Bool(_)
            | K::Char(_)
            | K::Str(_)
            | K::ByteStr(_)
            | K::Const(..)
            | K::Var(_)
            | K::Discard(_)
            | K::Forget(_)
            | K::Destroy { .. }
            | K::Cancel(_)
            | K::Return(None)
            | K::Break(_, None)
            | K::Continue(_)
            | K::Hole(..)
            | K::Reflect(_)
            | K::ReflectLit { clause: None, .. }
            | K::Uninit => {}
            K::ReflectField(b, _) => self.expr(b),
            K::WithCanon {
                cap, effect, body, ..
            } => self.scoped(vec![capb(cap, Some(effect.as_str()))], body),
            K::FieldLoop { body, .. }
            | K::ReflectLit {
                clause: Some(weir::syntax::FieldClause { value: body, .. }),
                ..
            } => self.block(body),
            K::VariantMatch {
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee);
                let mark = self.env.len();
                self.env.extend(binder.iter().map(|(n, _)| val(n)));
                self.expr(then);
                self.env.truncate(mark);
                self.expr(otherwise);
            }
            K::ReflectMatch {
                scrutinee,
                binder,
                arm,
                ..
            } => {
                self.expr(scrutinee);
                let mark = self.env.len();
                self.env.extend(binder.iter().map(|(n, _)| val(n)));
                self.expr(arm);
                self.env.truncate(mark);
            }
            K::StructLit(_, _, fs) => fs.iter_mut().for_each(|f| self.expr(&mut f.value)),
            K::New { init, .. } => init.exprs_mut().for_each(|x| self.expr(x)),
            K::Dyn { closure, .. } => self.expr(closure),
            K::Field(b, _)
            | K::Borrow(_, b)
            | K::Deref(b, _)
            | K::Event(b)
            | K::Resume(_, b)
            | K::Abort(b)
            | K::Return(Some(b))
            | K::Break(_, Some(b)) => self.expr(b),
            K::Assign(a, b) | K::Binary(_, a, b) => {
                self.expr(a);
                self.expr(b);
            }
            K::Call { args, .. } | K::Perform { args, .. } | K::ArrayLit(args) => {
                args.iter_mut().for_each(|a| self.expr(a))
            }
            K::If(c, t, f) => {
                self.expr(c);
                self.block(t);
                self.block(f);
            }
            K::With {
                cap,
                handler,
                args,
                body,
                ..
            } => {
                args.iter_mut().for_each(|a| self.expr(a));
                let effect = self.cx.handler_effect.get(handler.as_str());
                self.scoped(vec![capb(cap, effect.map(String::as_str))], body);
            }
            K::Activate { body, .. }
            | K::Loop(_, body)
            | K::Block(body)
            | K::Shield(body)
            | K::Within(_, body)
            | K::Unsafe(body) => self.block(body),
            K::OnAbort(x, g) => {
                self.expr(x);
                match g {
                    Guard::Block(b) => self.block(b),
                    Guard::Canonical(..) => {}
                }
            }
            K::Closure {
                caps, params, body, ..
            } => {
                let mut binds = cap_binds(caps);
                binds.extend(params.iter().map(|p| typed(&p.name, Some(p.ty.clone()))));
                self.scoped(binds, body);
            }
            K::Par {
                var: v, n, body, ..
            } => {
                self.expr(n);
                self.scoped(vec![val(v)], body);
            }
            K::For {
                var: v,
                lo,
                hi,
                body,
                ..
            } => {
                self.expr(lo);
                self.expr(hi);
                self.scoped(vec![val(v)], body);
            }
            K::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for a in arms {
                    let mark = self.env.len();
                    let binders = a.pats.iter().flat_map(|p| &p.binders);
                    self.env.extend(binders.map(|(n, _)| val(n)));
                    self.expr(&mut a.body);
                    self.env.truncate(mark);
                }
            }
        }
    }

    fn item(&mut self, it: &mut ItemMut<'_>) {
        match it {
            ItemMut::Fn(f) => {
                let mut binds = cap_binds(&f.caps);
                binds.extend(f.params.iter().map(|p| typed(&p.name, Some(p.ty.clone()))));
                self.scoped(binds, &mut f.body);
            }
            ItemMut::Struct(s) => {
                if let Some(d) = &mut s.drop {
                    let mut binds = cap_binds(&d.caps);
                    let me = Ty::Named(s.name.as_str().into(), None, vec![]);
                    binds.push(typed("self", Some(me)));
                    self.scoped(binds, &mut d.body);
                }
            }
            ItemMut::Handler(h) => {
                let caps = cap_binds(&h.caps);
                let me = typed(
                    "self",
                    Some(Ty::Named(h.name.as_str().into(), None, vec![])),
                );
                for c in &mut h.clauses {
                    let mut binds = caps.clone();
                    binds.push(me.clone());
                    binds.extend(c.params.iter().map(|p| typed(&p.name, Some(p.ty.clone()))));
                    binds.extend(c.cont.iter().map(|k| val(k)));
                    self.scoped(binds, &mut c.body);
                }
                if let Some(b) = &mut h.finally {
                    let mut binds = caps;
                    binds.push(me);
                    binds.extend(h.finally_cap.iter().map(|c| capb(c, Some(&h.effect))));
                    self.scoped(binds, b);
                }
            }
            ItemMut::Extern(x) => {
                let binds = (x.params.iter())
                    .map(|p| typed(&p.name, Some(p.ty.clone())))
                    .collect();
                if let Some(b) = &mut x.body {
                    self.scoped(binds, b);
                }
            }
            // The initialiser's capabilities, bound by the compile-time root.
            ItemMut::Const(c) => self.scoped(cap_binds(&c.caps), &mut c.body),
            ItemMut::Enum(_) | ItemMut::Effect(_) | ItemMut::Alias(_) => {}
        }
    }
}

fn walk_items(items: &mut [ItemMut<'_>], cx: &Cx, f: &mut VisitFn<'_>) {
    let mut w = Walk {
        cx,
        env: vec![],
        f,
        stop: false,
    };
    for it in items {
        w.env.clear();
        w.item(it);
        if w.stop {
            return;
        }
    }
}

fn walk_prog(p: &mut Program, cx: &Cx, f: &mut VisitFn<'_>) {
    walk_items(&mut user_items(p), cx, f)
}

/// `f` on every block and expression of the user file's bodies (`common::walk` order).
fn each_node_mut(p: &mut Program, f: &mut impl FnMut(ChildMut<'_>)) {
    for b in walk::user_bodies_mut(p) {
        walk::walk_mut(ChildMut::Block(b), f);
    }
}

type SiteFn<'f> = dyn FnMut(&mut ChildMut<'_>, &[Bind]) -> bool + 'f;
type ActFn<'f> = dyn FnMut(ChildMut<'_>, &[Bind], &mut Rng) -> bool + 'f;

/// Picks the k-th site uniformly and applies `act` there.
fn at_site(
    p: &mut Program,
    cx: &Cx,
    rng: &mut Rng,
    is_site: &mut SiteFn<'_>,
    act: &mut ActFn<'_>,
) -> bool {
    let mut n = 0;
    walk_prog(p, cx, &mut |mut v, env| {
        n += usize::from(is_site(&mut v, env));
        false
    });
    if n == 0 {
        return false;
    }
    let k = rng.below(n);
    let (mut i, mut ok) = (0, false);
    walk_prog(p, cx, &mut |mut v, env| {
        if !is_site(&mut v, env) {
            return false;
        }
        if i == k {
            ok = act(v, env, rng);
            return true;
        }
        i += 1;
        false
    });
    ok
}

/// Blocks nested in `e` that `keep` admits (`e` itself is no block).
fn count_blocks(e: &Expr, keep: &dyn Fn(&Block) -> bool) -> usize {
    (walk::nodes([Child::Expr(e)]))
        .filter(|n| matches!(n, Child::Block(b) if keep(b)))
        .count()
}

fn nth_block<R>(
    e: &mut Expr,
    k: usize,
    keep: &dyn Fn(&Block) -> bool,
    f: impl FnOnce(&mut Block) -> R,
) -> Option<R> {
    let (mut i, mut f, mut out) = (0, Some(f), None);
    walk::walk_mut(ChildMut::Expr(e), &mut |n| {
        if let ChildMut::Block(b) = n
            && keep(b)
        {
            if i == k {
                out = f.take().map(|f| f(b));
            }
            i += 1;
        }
    });
    out
}

fn has_block(e: &Expr) -> bool {
    walk::nodes([Child::Expr(e)]).any(|n| matches!(n, Child::Block(_)))
}

/// Whether `e` holds no block and at most `limit` nodes; reads at most `limit + 1` of them.
fn blockless_within(e: &Expr, limit: usize) -> bool {
    let mut n = 0;
    for x in walk::nodes([Child::Expr(e)]) {
        n += 1;
        if n > limit || matches!(x, Child::Block(_)) {
            return false;
        }
    }
    true
}

/// The statements and tail of a block as one list of units: `stmts[..]`, then the tail.
fn units(b: &Block) -> usize {
    b.stmts.len() + usize::from(b.tail.is_some())
}

fn unit(b: &Block, i: usize) -> &Expr {
    match b.stmts.get(i) {
        Some(s) => stmt_expr(s),
        None => b.tail.as_ref().expect("tail unit"),
    }
}

fn unit_mut(b: &mut Block, i: usize) -> &mut Expr {
    match b.stmts.get_mut(i) {
        Some(s) => stmt_expr_mut(s),
        None => b.tail.as_mut().expect("tail unit"),
    }
}

// ---------------------------------------------------------------- identifiers and types

/// Every identifier slot of a node and its subtree (values, capabilities, items, regions,
/// type parameters, binders), excluding field and op names, labels and hole names, which are
/// their own namespaces.
fn idents_expr(e: &mut Expr, f: &mut dyn FnMut(&mut String)) {
    walk::walk_mut(ChildMut::Expr(e), &mut |n| idents_here(n, f));
}

fn idents_block(b: &mut Block, f: &mut dyn FnMut(&mut String)) {
    walk::walk_mut(ChildMut::Block(b), &mut |n| idents_here(n, f));
}

fn idents_here(n: ChildMut<'_>, f: &mut dyn FnMut(&mut String)) {
    match n {
        ChildMut::Block(b) => {
            for s in &mut b.stmts {
                if let Stmt::Let { name, ty, .. } = s {
                    f(name);
                    if let Some(t) = ty {
                        idents_ty(t, f);
                    }
                }
            }
        }
        ChildMut::Expr(e) => idents_node(e, f),
    }
}

fn idents_cap_arg(c: &mut CapArg, f: &mut dyn FnMut(&mut String)) {
    match &mut c.kind {
        CapArgKind::Name(n) | CapArgKind::Region(n, _) => f(n),
    }
}

fn cap_param_names(c: &mut CapParam, f: &mut dyn FnMut(&mut String)) {
    f(&mut c.name);
    f(&mut c.effect);
    if let Some(r) = &mut c.region {
        f(r);
    }
    for a in c.bound.row.iter_mut().flatten() {
        match a {
            BoundRowAtom::Name(n) => f(n),
            BoundRowAtom::Rest { except, .. } => except.iter_mut().flatten().for_each(&mut *f),
        }
    }
}

fn idents_cap_param(c: &mut CapParam, f: &mut dyn FnMut(&mut String)) {
    cap_param_names(c, f);
    c.effect_args.iter_mut().for_each(|(t, _)| idents_ty(t, f));
}

/// The identifiers of one node (not its children).
fn idents_node(e: &mut Expr, f: &mut dyn FnMut(&mut String)) {
    node_tys(e, &mut |t, _| idents_ty(t, f));
    use ExprKind as K;
    match &mut e.kind {
        K::Var(n)
        | K::Discard(n)
        | K::Forget(n)
        | K::Cancel(n)
        | K::Resume(n, _)
        | K::Const(n, _)
        | K::StructLit(n, _, _) => f(n),
        K::Dyn { cap, .. } => idents_cap_arg(cap, f),
        K::New { cap, name, .. } => {
            idents_cap_arg(cap, f);
            f(name);
        }
        K::Call { callee, caps, .. } => {
            f(callee);
            caps.iter_mut().for_each(|c| idents_cap_arg(c, f));
        }
        K::Perform { cap, .. } => f(cap),
        K::With {
            cap, handler, caps, ..
        } => {
            f(cap);
            f(handler);
            caps.iter_mut().for_each(|c| idents_cap_arg(c, f));
        }
        K::Activate { region, .. } => f(region),
        K::Destroy { caps, var } => {
            f(var);
            if let Some(cs) = caps {
                cs.iter_mut().for_each(|c| idents_cap_arg(c, f));
            }
        }
        K::OnAbort(_, Guard::Canonical(n, _)) => f(n),
        K::Closure {
            rparams,
            caps,
            params,
            ..
        } => {
            rparams.iter_mut().for_each(&mut *f);
            caps.iter_mut().for_each(|c| cap_param_names(c, f));
            params.iter_mut().for_each(|p| f(&mut p.name));
        }
        K::Par { cap, var, .. } => {
            f(cap);
            f(var);
        }
        K::For { var, .. } => f(var),
        K::Match { arms, .. } => {
            for p in arms.iter_mut().flat_map(|a| &mut a.pats) {
                f(&mut p.variant);
                p.binders.iter_mut().for_each(|(n, _)| f(n));
            }
        }
        K::Unit
        | K::Int(_)
        | K::IntLit(..)
        | K::FloatLit(..)
        | K::Bool(_)
        | K::Char(_)
        | K::Str(_)
        | K::ByteStr(_)
        | K::Field(..)
        | K::ArrayLit(_)
        | K::Borrow(..)
        | K::Deref(..)
        | K::Assign(..)
        | K::If(..)
        | K::Event(_)
        | K::Loop(..)
        | K::Block(_)
        | K::Shield(_)
        | K::Within(..)
        | K::Unsafe(_)
        | K::OnAbort(_, Guard::Block(_))
        | K::Binary(..)
        | K::Abort(_)
        | K::Return(_)
        | K::Break(..)
        | K::Continue(_)
        | K::Hole(..)
        | K::Uninit => {}
        K::WithCanon {
            cap, effect, caps, ..
        } => {
            f(cap);
            f(effect);
            caps.iter_mut().for_each(|c| idents_cap_arg(c, f));
        }
        K::FieldLoop { var, domain, .. } => {
            f(var);
            if let LoopDomain::VariantFields(v, _) = domain {
                f(v);
            }
        }
        K::ReflectField(_, b) | K::Reflect(ReflectQuery::Name(b) | ReflectQuery::Index(b)) => f(b),
        K::Reflect(ReflectQuery::TypeName(..)) => {}
        K::VariantMatch {
            variant, binder, ..
        } => {
            f(variant);
            if let Some((p, _)) = binder {
                f(p);
            }
        }
        K::ReflectLit { clause, domain } => {
            if let Some(c) = clause {
                f(&mut c.field);
            }
            if let LoopDomain::VariantFields(v, _) = domain {
                f(v);
            }
        }
        K::ReflectMatch {
            variant, binder, ..
        } => {
            f(variant);
            if let Some((p, _)) = binder {
                f(p);
            }
        }
    }
}

/// `f` over the name a `Ty::Named` holds, which it shares as text.
fn ident_name(n: &mut weir::syntax::TyName, f: &mut dyn FnMut(&mut String)) {
    let mut s = n.to_string();
    f(&mut s);
    *n = s.into();
}

fn idents_ty(t: &mut Ty, f: &mut dyn FnMut(&mut String)) {
    match t {
        Ty::Named(n, h, args) => {
            ident_name(n, f);
            if let Some(h) = h {
                ident_name(h, f);
            }
            args.iter_mut().for_each(|a| idents_ty(a, f));
        }
        Ty::Boxed(r, b) | Ty::RRef(r, b) | Ty::Ptr(r, b) | Ty::Gen(r, b) | Ty::Rc(_, r, b) => {
            f(r);
            idents_ty(b, f);
        }
        Ty::Mem(r) => {
            f(r);
        }
        Ty::Slice(b) => idents_ty(b, f),
        Ty::Borrow(_, b, origins) => {
            idents_ty(b, f);
            if let Some(os) = origins {
                for origin in os.iter_mut() {
                    origin.path.iter_mut().for_each(&mut *f);
                    if let Some((lo, hi)) = &mut origin.range {
                        lo.path.iter_mut().for_each(&mut *f);
                        hi.path.iter_mut().for_each(&mut *f);
                    }
                }
            }
        }
        Ty::Param(n) => f(n),
        Ty::Fn(fty) | Ty::Dyn(_, _, _, fty) => {
            let FnTy {
                rparams: rs,
                caps,
                params: ps,
                ret: r,
                limit: env,
                ..
            } = &mut **fty;
            if let Some(b) = env {
                idents_bound(b, f);
            }
            rs.iter_mut().for_each(&mut *f);
            caps.iter_mut().for_each(|c| idents_cap_param(c, f));
            ps.iter_mut().for_each(|p| idents_ty(p, f));
            idents_ty(r, f);
        }
        Ty::Simd(weir::syntax::Len::Const(n, _), _)
        | Ty::Mask(weir::syntax::Len::Const(n, _), _)
        | Ty::Array(weir::syntax::Len::Const(n, _), _) => {
            let mut s = n.to_string();
            f(&mut s);
            *n = s.into();
            if let Ty::Array(_, b) = t {
                idents_ty(b, f);
            }
        }
        Ty::Owner(_, r, a) => {
            if let Some(r) = r {
                f(r);
            }
            a.iter_mut().for_each(|a| idents_ty(a, f))
        }
        Ty::Cont(b, _)
        | Ty::Queue(b, _)
        | Ty::Atomic(b)
        | Ty::Mutex(b)
        | Ty::Slots(b, _)
        | Ty::Array(_, b) => idents_ty(b, f),
        Ty::Unit
        | Ty::Int
        | Ty::Char
        | Ty::Bool
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..) => {}
    }
}

fn idents_tparams(tps: &mut [TypeParam], f: &mut dyn FnMut(&mut String)) {
    for tp in tps {
        f(&mut tp.name);
        if let Some((d, _)) = &mut tp.default {
            idents_ty(d, f);
        }
        if let Some(ds) = &mut tp.bound.drops {
            ds.iter_mut().for_each(|(n, _)| f(n));
        }
    }
}

/// Every identifier slot of an item, its own name included.
fn idents_item(it: &mut ItemMut<'_>, f: &mut dyn FnMut(&mut String)) {
    match it {
        ItemMut::Fn(d) => {
            f(&mut d.name);
            idents_tparams(&mut d.tparams, f);
            d.caps.iter_mut().for_each(|c| idents_cap_param(c, f));
            for p in &mut d.params {
                f(&mut p.name);
                idents_ty(&mut p.ty, f);
            }
            idents_ty(&mut d.ret, f);
            if let Some(b) = &mut d.limit {
                idents_bound(b, f);
            }
            idents_block(&mut d.body, f);
        }
        ItemMut::Struct(s) => {
            f(&mut s.name);
            idents_tparams(&mut s.tparams, f);
            s.fields.iter_mut().for_each(|p| idents_ty(&mut p.ty, f));
            if let Some(g) = &mut s.on_abort {
                f(g);
            }
            if let Some(d) = &mut s.drop {
                d.caps.iter_mut().for_each(|c| idents_cap_param(c, f));
                idents_block(&mut d.body, f);
            }
        }
        ItemMut::Enum(e) => {
            f(&mut e.name);
            idents_tparams(&mut e.tparams, f);
            for v in &mut e.variants {
                f(&mut v.name);
                v.fields.iter_mut().for_each(|(t, _)| idents_ty(t, f));
            }
        }
        ItemMut::Effect(e) => {
            f(&mut e.name);
            idents_tparams(&mut e.tparams, f);
            for o in &mut e.ops {
                o.params.iter_mut().for_each(|p| idents_ty(&mut p.ty, f));
                idents_ty(&mut o.ret, f);
            }
        }
        ItemMut::Handler(h) => {
            f(&mut h.name);
            f(&mut h.effect);
            idents_tparams(&mut h.tparams, f);
            h.caps.iter_mut().for_each(|c| idents_cap_param(c, f));
            h.fields.iter_mut().for_each(|p| idents_ty(&mut p.ty, f));
            h.effect_args.iter_mut().for_each(|(t, _)| idents_ty(t, f));
            if let Some(c) = &mut h.attrs.region_from {
                f(c);
            }
            for c in &mut h.clauses {
                for p in &mut c.params {
                    f(&mut p.name);
                    idents_ty(&mut p.ty, f);
                }
                if let Some(k) = &mut c.cont {
                    f(k);
                }
                idents_block(&mut c.body, f);
            }
            if let Some(c) = &mut h.finally_cap {
                f(c);
            }
            if let Some(b) = &mut h.finally {
                idents_block(b, f);
            }
        }
        ItemMut::Extern(x) => {
            f(&mut x.name);
            for p in &mut x.params {
                f(&mut p.name);
                idents_ty(&mut p.ty, f);
            }
            idents_ty(&mut x.ret, f);
            if let Some(b) = &mut x.body {
                idents_block(b, f);
            }
        }
        // Its capabilities are not written: the parser names them after the root effects.
        ItemMut::Const(c) => {
            f(&mut c.name);
            idents_ty(&mut c.ty, f);
            idents_block(&mut c.body, f);
        }
        ItemMut::Alias(a) => {
            f(&mut a.name);
            idents_bound(&mut a.expr, f);
        }
    }
}

/// The bounds and effects bound expression `b` names.
fn idents_bound(b: &mut BoundExpr, f: &mut dyn FnMut(&mut String)) {
    for t in &mut b.terms {
        match t {
            BoundTerm::Named(n) => f(n),
            BoundTerm::Parts {
                names: Some(BoundNames::Only(es) | BoundNames::Except(es)),
                ..
            } => es.iter_mut().for_each(&mut *f),
            BoundTerm::Parts { .. } => {}
        }
    }
}

fn rename_map(m: &BTreeMap<String, String>) -> impl FnMut(&mut String) + '_ {
    move |s: &mut String| {
        if let Some(n) = m.get(s.as_str()) {
            *s = n.clone();
        }
    }
}

fn ty_nodes(t: &mut Ty) -> usize {
    let mut n = 1;
    t.children_mut().for_each(|c| n += ty_nodes(c));
    n
}

/// `f` on the `k`-th node of `t`, pre-order.
fn nth_ty_node<R>(
    t: &mut Ty,
    k: &mut usize,
    f: &mut Option<impl FnOnce(&mut Ty) -> R>,
) -> Option<R> {
    if *k == 0 {
        return f.take().map(|f| f(t));
    }
    *k -= 1;
    let mut out = None;
    t.children_mut().for_each(|c| {
        if f.is_some() {
            out = out.take().or_else(|| nth_ty_node(c, k, f));
        }
    });
    out
}

/// Where a type is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pos {
    Field,
    Payload,
    Param,
    Ret,
    Let,
    Targ,
    Closure,
    ClauseParam,
    OpParam,
    OpRet,
    HandlerField,
    EffectArg,
    Default,
    Const,
    Hole,
}

impl Pos {
    fn name(self) -> &'static str {
        match self {
            Pos::Field => "field",
            Pos::Payload => "payload",
            Pos::Param => "param",
            Pos::Ret => "ret",
            Pos::Let => "let",
            Pos::Targ => "targ",
            Pos::Closure => "closure",
            Pos::ClauseParam => "clause-param",
            Pos::OpParam => "op-param",
            Pos::OpRet => "op-ret",
            Pos::HandlerField => "handler-field",
            Pos::EffectArg => "effect-arg",
            Pos::Default => "default",
            Pos::Const => "const",
            Pos::Hole => "hole",
        }
    }
}

type TyFn<'f> = dyn FnMut(&mut Ty, Pos) + 'f;

fn cap_tys(cs: &mut [CapParam], f: &mut TyFn<'_>) {
    for c in cs {
        c.effect_args
            .iter_mut()
            .for_each(|(t, _)| f(t, Pos::EffectArg));
    }
}

/// The types written at one node (not its children).
fn node_tys(e: &mut Expr, f: &mut TyFn<'_>) {
    use ExprKind as K;
    match &mut e.kind {
        K::StructLit(_, targs, _)
        | K::New { targs, .. }
        | K::Call { targs, .. }
        | K::With { targs, .. }
        | K::WithCanon { targs, .. } => targs.iter_mut().for_each(|(t, _)| f(t, Pos::Targ)),
        K::FieldLoop {
            domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
            ..
        }
        | K::Reflect(ReflectQuery::TypeName(t, _)) => f(t, Pos::Targ),
        K::Closure {
            caps, params, ret, ..
        } => {
            cap_tys(caps, f);
            params.iter_mut().for_each(|p| f(&mut p.ty, Pos::Closure));
            f(ret, Pos::Closure);
        }
        K::Hole(_, Some((t, _))) => f(t, Pos::Hole),
        K::Unit
        | K::Int(_)
        | K::IntLit(..)
        | K::FloatLit(..)
        | K::Bool(_)
        | K::Char(_)
        | K::Str(_)
        | K::ByteStr(_)
        | K::Var(_)
        | K::Const(..)
        | K::Field(..)
        | K::ArrayLit(_)
        | K::Borrow(..)
        | K::Deref(..)
        | K::Assign(..)
        | K::Perform { .. }
        | K::If(..)
        | K::Activate { .. }
        | K::Discard(_)
        | K::Forget(_)
        | K::Destroy { .. }
        | K::Event(_)
        | K::Loop(..)
        | K::For { .. }
        | K::Block(_)
        | K::Shield(_)
        | K::Within(..)
        | K::Unsafe(_)
        | K::OnAbort(..)
        | K::Binary(..)
        | K::Resume(..)
        | K::Cancel(_)
        | K::Abort(_)
        | K::Par { .. }
        | K::Match { .. }
        | K::Return(_)
        | K::Break(..)
        | K::Continue(_)
        | K::Hole(_, None)
        | K::FieldLoop { .. }
        | K::ReflectField(..)
        | K::Reflect(_)
        | K::VariantMatch { .. }
        | K::ReflectLit { .. }
        | K::ReflectMatch { .. }
        | K::Dyn { .. }
        | K::Uninit => {}
    }
}

/// Every written type slot of the user file (top-level types; subterms via `Ty::children_mut`).
fn each_ty(p: &mut Program, f: &mut TyFn<'_>) {
    for mut it in user_items(p) {
        match &mut it {
            ItemMut::Fn(d) => {
                cap_tys(&mut d.caps, f);
                d.params.iter_mut().for_each(|p| f(&mut p.ty, Pos::Param));
                f(&mut d.ret, Pos::Ret);
            }
            ItemMut::Struct(s) => {
                s.fields.iter_mut().for_each(|p| f(&mut p.ty, Pos::Field));
                if let Some(d) = &mut s.drop {
                    cap_tys(&mut d.caps, f);
                }
            }
            ItemMut::Enum(e) => {
                for v in &mut e.variants {
                    v.fields.iter_mut().for_each(|(t, _)| f(t, Pos::Payload));
                }
            }
            ItemMut::Effect(e) => {
                for o in &mut e.ops {
                    o.params.iter_mut().for_each(|p| f(&mut p.ty, Pos::OpParam));
                    f(&mut o.ret, Pos::OpRet);
                }
            }
            ItemMut::Handler(h) => {
                cap_tys(&mut h.caps, f);
                h.fields
                    .iter_mut()
                    .for_each(|p| f(&mut p.ty, Pos::HandlerField));
                h.effect_args
                    .iter_mut()
                    .for_each(|(t, _)| f(t, Pos::EffectArg));
                for c in &mut h.clauses {
                    c.params
                        .iter_mut()
                        .for_each(|p| f(&mut p.ty, Pos::ClauseParam));
                }
            }
            ItemMut::Extern(x) => {
                x.params.iter_mut().for_each(|p| f(&mut p.ty, Pos::Param));
                f(&mut x.ret, Pos::Ret);
            }
            ItemMut::Const(c) => f(&mut c.ty, Pos::Const),
            ItemMut::Alias(_) => {}
        }
        if let Some(tps) = it.tparams() {
            for tp in tps {
                if let Some((d, _)) = &mut tp.default {
                    f(d, Pos::Default);
                }
            }
        }
    }
    each_node_mut(p, &mut |n| match n {
        ChildMut::Block(b) => {
            for s in &mut b.stmts {
                if let Stmt::Let { ty: Some(t), .. } = s {
                    f(t, Pos::Let);
                }
            }
        }
        ChildMut::Expr(e) => node_tys(e, f),
    });
}

// ---------------------------------------------------------------- pools

/// Small expressions and places of the user file, for operators that copy one.
struct Exprs {
    small: Vec<Expr>,
    /// Small expressions whose type the syntax shows, typed where they occur.
    typed: Vec<(Ty, Expr)>,
    places: Vec<Expr>,
}

/// The longest expression, in printed bytes, `Exprs::small` holds; every node prints at least
/// one byte, so no larger tree is printed to find out.
const SMALL: usize = 40;

fn place_root(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::Field(b, _) | ExprKind::Deref(b, _) => place_root(b),
        _ => None,
    }
}

fn exprs(p: &mut Program, cx: &Cx) -> Exprs {
    let mut small = BTreeMap::new();
    let mut typed = BTreeMap::new();
    let mut places = BTreeMap::new();
    walk_prog(p, cx, &mut |v, env| {
        let ChildMut::Expr(e) = v else { return false };
        let (place, short) = (e.is_place(), blockless_within(e, SMALL));
        if !place && !short {
            return false;
        }
        let text = weir::print::expr(e);
        if place {
            places.entry(text.clone()).or_insert_with(|| e.clone());
        }
        if short && text.len() <= SMALL {
            if let Some(t) = shallow_ty(e, env, cx) {
                typed.entry(text.clone()).or_insert_with(|| (t, e.clone()));
            }
            small.entry(text).or_insert_with(|| e.clone());
        }
        false
    });
    Exprs {
        small: small.into_values().collect(),
        typed: typed.into_values().collect(),
        places: places.into_values().collect(),
    }
}

/// The types written in the user file, subterms included, and the regions they name.
struct Types {
    tys: Vec<Ty>,
    regions: Vec<String>,
}

fn types(p: &mut Program) -> Types {
    fn subterms(t: &mut Ty, out: &mut BTreeSet<Ty>) {
        out.insert(t.clone());
        t.children_mut().for_each(|c| subterms(c, out));
    }
    let mut tys = BTreeSet::new();
    let mut regions = BTreeSet::from(["_".to_string(), "heap".to_string()]);
    each_ty(p, &mut |t, _| {
        let mut rs = Vec::new();
        t.regions(&mut rs);
        regions.extend(rs);
        subterms(t, &mut tys);
    });
    Types {
        tys: tys.into_iter().collect(),
        regions: regions.into_iter().collect(),
    }
}

// ---------------------------------------------------------------- the mutation context

/// A seed program of the mutation operators.
pub struct Seed {
    pub name: String,
    pub text: String,
    /// A `tests/corpus/reject` or `tests/surface/reject` case.
    pub reject: bool,
    /// The text is a surface program (`load_surface_seeds`).
    pub surface: bool,
    /// Its parse, on first use: a worker parses only the seeds its mutants start from or splice
    /// from (`Mut::donor`), where parsing all of them cost each worker a minute of CPU and
    /// gigabytes (4.1 GiB at 7f445f940). It is all a worker keeps from one mutant to the next
    /// (decision 6794).
    parsed: OnceLock<Parsed>,
}

/// A seed's program, and what splicing reads of it.
pub struct Parsed {
    pub prog: Program,
    /// The user file's items, for splicing.
    items: Vec<Item>,
    /// Each name `items` declare, to the first item declaring it.
    declares: BTreeMap<String, usize>,
}

impl Parsed {
    fn of(text: &str) -> Option<Parsed> {
        let mut prog = weir::Analysis::new("seed.w", text).into_program().ok()?;
        let user = user_items(&mut prog);
        let mut declares = BTreeMap::new();
        for (i, it) in user.iter().enumerate() {
            for (_, n) in it.names() {
                declares.entry(n.to_string()).or_insert(i);
            }
        }
        let items = user.iter().map(ItemMut::cloned).collect();
        Some(Parsed {
            prog,
            items,
            declares,
        })
    }
}

impl Seed {
    /// A seed of `text`, which parses: `load_seeds` kept only seeds that do.
    pub fn new(name: String, text: String, reject: bool, surface: bool) -> Seed {
        Seed {
            name,
            text,
            reject,
            surface,
            parsed: OnceLock::new(),
        }
    }

    /// The parse of a seed of Core W.
    pub fn parsed(&self) -> &Parsed {
        (self.parsed).get_or_init(|| Parsed::of(&self.text).expect("a seed parses"))
    }
}

/// The Core W of surface program `text`, the std items it loads among its own.
pub fn elaborated(text: &str) -> Option<String> {
    let loader = &weir::package::FsLoader;
    let an = weir::Analysis::load("mutant.weir", text, loader, Default::default());
    Some(weir::print::program(&an.into_program().ok()?))
}

/// The cases of `tests/surface/{accept,reject}`, whether or not they elaborate, named `surface-<stem>` and
/// `surface-reject-<stem>`: what a rule refuses there is a hole's neighbour in the code people write.
/// One that loads modules of its own is left out: a mutant is one text.
pub fn load_surface_seeds(keep: impl Fn(&str, &str) -> bool) -> Vec<Seed> {
    use crate::common;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface");
    let mut texts = Vec::new();
    for (dir, reject) in [("accept", false), ("reject", true)] {
        for f in common::case_files_ext(&root, dir, "weir") {
            let stem = f.file_stem().expect("a stem").to_string_lossy();
            let name = format!("surface-{}{stem}", if reject { "reject-" } else { "" });
            let text = std::fs::read_to_string(&f).expect("read seed");
            let own = |l: &str| l.starts_with("use ") && !l.starts_with("use std::");
            if text.contains("fn main") && !text.lines().any(own) && keep(&name, &text) {
                texts.push((name, text, reject));
            }
        }
    }
    (texts.into_iter())
        .map(|(name, text, reject)| Seed::new(name, text, reject, true))
        .collect()
}

/// The repository's programs that parse, as seeds: `tests/corpus/{accept,reject}`, the ```weir
/// blocks of docs/core-examples.md, `examples/core/*.w` and the programs of `tests/std/` elaborated to
/// Core W with the std modules they load (decision 825); only those `keep(name, text)` admits
/// are parsed, and the parse is not kept: a seed parses again on first use (`Seed::parsed`), so
/// the mutation fuzzer's parent, which judges seeds by their text, holds no parse (keeping them
/// all, it held 4.4–5.0 GiB through the run at 7f445f940). Names: `<stem>`, `reject-<stem>`,
/// `examples.md-<line>`, `examples-<stem>`, `std-<stem>`.
pub fn load_seeds(keep: impl Fn(&str, &str) -> bool) -> Vec<Seed> {
    use crate::common;
    let stem = |f: &std::path::Path| f.file_stem().unwrap().to_string_lossy().into_owned();
    let read = |f: &std::path::Path| std::fs::read_to_string(f).expect("read seed");
    let mut texts: Vec<(String, String, bool)> = Vec::new();
    let corpus = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    for f in common::case_files(&corpus, "accept") {
        texts.push((stem(&f), read(&f), false));
    }
    for f in common::case_files(&corpus, "reject") {
        texts.push((format!("reject-{}", stem(&f)), read(&f), true));
    }
    for p in common::examples_md_programs(&common::examples_md()) {
        texts.push((format!("examples.md-{}", p.line), p.src, false));
    }
    for f in common::example_files("w") {
        texts.push((format!("examples-{}", stem(&f)), read(&f), false));
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let std_files = common::case_files_ext(root, "tests/std", "weir");
    let std_seeds = common::par_map(&std_files, |f| {
        let an = weir::Analysis::load(
            &f.to_string_lossy(),
            &read(f),
            &weir::package::FsLoader,
            Default::default(),
        );
        let prog = an.into_program().ok()?;
        Some((
            format!("std-{}", stem(f)),
            weir::print::program(&prog),
            false,
        ))
    });
    texts.extend(std_seeds.into_iter().flatten());
    texts.retain(|(name, text, _)| keep(name, text));
    common::par_map(&texts, |(name, text, reject)| {
        Parsed::of(text)?;
        Some(Seed::new(name.clone(), text.clone(), *reject, false))
    })
    .into_iter()
    .flatten()
    .collect()
}

pub struct Mut<'s> {
    pub rng: Rng,
    seeds: &'s [Seed],
    fresh: usize,
}

impl<'s> Mut<'s> {
    pub fn new(rng: Rng, seeds: &'s [Seed]) -> Mut<'s> {
        Mut {
            rng,
            seeds,
            fresh: 0,
        }
    }

    fn fresh(&mut self, base: &str) -> String {
        self.fresh += 1;
        format!("{base}{}", self.fresh)
    }

    /// A seed of Core W: one of the surface would bring all of std that it loads.
    fn donor(&mut self) -> &'s Parsed {
        let core = self.seeds.partition_point(|s| !s.surface);
        self.seeds[self.rng.below(core.max(1))].parsed()
    }
}

/// A mutation operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Op {
    StmtDel,
    StmtDup,
    StmtSwap,
    StmtMove,
    StmtSink,
    StmtHoist,
    StmtIf,
    StmtClosure,
    StmtSpawn,
    SpawnBeforeBorrow,
    StmtGuard,
    StmtCopy,
    StmtToFinally,
    StmtToClause,
    VarRename,
    BorrowFlip,
    MatchFlip,
    ExprReplace,
    WriteInsert,
    AliasLet,
    BorrowLet,
    ElemWrite,
    ConsumeInsert,
    StoreToHelper,
    AssignToReplace,
    OwnerSwap,
    HandlerAttr,
    DeclAlign,
    ClauseKind,
    EffectOpKind,
    KeepFlip,
    MutFlip,
    TestFlip,
    CapBound,
    TparamBound,
    TparamDefault,
    Ty,
    TargSwap,
    TargBorrow,
    ItemRename,
    BinderRename,
    CarryLocal,
    CarryParam,
    CarryCode,
    CarryOver,
    SpliceItem,
    SpliceStmt,
}

impl Op {
    pub const ALL: [Op; 47] = [
        Op::StmtDel,
        Op::StmtDup,
        Op::StmtSwap,
        Op::StmtMove,
        Op::StmtSink,
        Op::StmtHoist,
        Op::StmtIf,
        Op::StmtClosure,
        Op::StmtSpawn,
        Op::SpawnBeforeBorrow,
        Op::StmtGuard,
        Op::StmtCopy,
        Op::StmtToFinally,
        Op::StmtToClause,
        Op::VarRename,
        Op::BorrowFlip,
        Op::MatchFlip,
        Op::ExprReplace,
        Op::WriteInsert,
        Op::AliasLet,
        Op::BorrowLet,
        Op::ElemWrite,
        Op::ConsumeInsert,
        Op::StoreToHelper,
        Op::AssignToReplace,
        Op::OwnerSwap,
        Op::HandlerAttr,
        Op::DeclAlign,
        Op::ClauseKind,
        Op::EffectOpKind,
        Op::KeepFlip,
        Op::MutFlip,
        Op::TestFlip,
        Op::CapBound,
        Op::TparamBound,
        Op::TparamDefault,
        Op::Ty,
        Op::TargSwap,
        Op::TargBorrow,
        Op::ItemRename,
        Op::BinderRename,
        Op::CarryLocal,
        Op::CarryParam,
        Op::CarryCode,
        Op::CarryOver,
        Op::SpliceItem,
        Op::SpliceStmt,
    ];

    /// Whether it edits text (`carry`), a surface program's too.
    pub fn is_carry(self) -> bool {
        matches!(
            self,
            Op::CarryLocal | Op::CarryParam | Op::CarryCode | Op::CarryOver
        )
    }

    pub fn name(self) -> &'static str {
        match self {
            Op::StmtDel => "stmt-del",
            Op::StmtDup => "stmt-dup",
            Op::StmtSwap => "stmt-swap",
            Op::StmtMove => "stmt-move",
            Op::StmtSink => "stmt-sink",
            Op::StmtHoist => "stmt-hoist",
            Op::StmtIf => "stmt-if",
            Op::StmtClosure => "stmt-closure",
            Op::StmtSpawn => "stmt-spawn",
            Op::SpawnBeforeBorrow => "spawn-before-borrow",
            Op::StmtGuard => "stmt-guard",
            Op::StmtCopy => "stmt-copy",
            Op::StmtToFinally => "stmt-to-finally",
            Op::StmtToClause => "stmt-to-clause",
            Op::VarRename => "var-rename",
            Op::BorrowFlip => "borrow-flip",
            Op::MatchFlip => "match-flip",
            Op::ExprReplace => "expr-replace",
            Op::WriteInsert => "write-insert",
            Op::AliasLet => "alias-let",
            Op::BorrowLet => "borrow-let",
            Op::ElemWrite => "elem-write",
            Op::ConsumeInsert => "consume-insert",
            Op::StoreToHelper => "store-to-helper",
            Op::AssignToReplace => "assign-to-replace",
            Op::OwnerSwap => "owner-swap",
            Op::HandlerAttr => "handler-attr",
            Op::DeclAlign => "decl-align",
            Op::ClauseKind => "clause-kind",
            Op::EffectOpKind => "op-kind",
            Op::KeepFlip => "keep-flip",
            Op::MutFlip => "mut-flip",
            Op::TestFlip => "test-flip",
            Op::CapBound => "cap-bound",
            Op::TparamBound => "tparam-bound",
            Op::TparamDefault => "tparam-default",
            Op::Ty => "ty",
            Op::TargSwap => "targ-swap",
            Op::TargBorrow => "targ-borrow",
            Op::ItemRename => "item-rename",
            Op::BinderRename => "binder-rename",
            Op::CarryLocal => "carry-local",
            Op::CarryParam => "carry-param",
            Op::CarryCode => "carry-code",
            Op::CarryOver => "carry-over",
            Op::SpliceItem => "splice-item",
            Op::SpliceStmt => "splice-stmt",
        }
    }

    /// How often `mutate` draws it, relative to the others.
    fn weight(self) -> u32 {
        match self {
            Op::TparamDefault => 1,
            Op::EffectOpKind
            | Op::StmtToClause
            | Op::TargSwap
            | Op::TargBorrow
            | Op::ItemRename
            | Op::SpliceItem
            | Op::KeepFlip
            | Op::DeclAlign
            | Op::MutFlip
            | Op::TestFlip => 2,
            Op::StmtDel
            | Op::StmtDup
            | Op::StmtHoist
            | Op::StmtIf
            | Op::StmtCopy
            | Op::StmtToFinally
            | Op::BorrowFlip
            | Op::MatchFlip
            | Op::HandlerAttr
            | Op::ClauseKind
            | Op::CapBound
            | Op::TparamBound
            | Op::StoreToHelper
            | Op::AssignToReplace
            | Op::OwnerSwap
            | Op::SpawnBeforeBorrow
            | Op::SpliceStmt => 3,
            Op::StmtSwap
            | Op::StmtMove
            | Op::StmtClosure
            | Op::ExprReplace
            | Op::BorrowLet
            | Op::ElemWrite
            | Op::ConsumeInsert
            | Op::CarryLocal
            | Op::CarryParam
            | Op::CarryCode
            | Op::CarryOver
            | Op::BinderRename => 4,
            Op::StmtSink | Op::StmtSpawn | Op::AliasLet => 5,
            Op::StmtGuard | Op::VarRename | Op::WriteInsert => 6,
            Op::Ty => 8,
        }
    }
}

impl FromStr for Op {
    type Err = String;
    fn from_str(s: &str) -> Result<Op, String> {
        (Op::ALL.into_iter())
            .find(|o| o.name() == s)
            .ok_or_else(|| format!("no mutation operator `{s}`"))
    }
}

/// An operator that found a site, refined by how or where it applied when it says.
#[derive(Clone, Debug)]
pub struct Applied {
    pub op: Op,
    pub how: Option<String>,
}

impl fmt::Display for Applied {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.how {
            Some(how) => write!(f, "{}@{how}", self.op.name()),
            None => f.write_str(self.op.name()),
        }
    }
}

impl FromStr for Applied {
    type Err = String;
    fn from_str(s: &str) -> Result<Applied, String> {
        let (op, how) = match s.split_once('@') {
            Some((op, how)) => (op, Some(how.to_string())),
            None => (s, None),
        };
        Ok(Applied {
            op: op.parse()?,
            how,
        })
    }
}

/// An operator that applied without refining how.
fn plain(hit: bool) -> Option<Option<String>> {
    hit.then_some(None)
}

/// Applies operator `op` to `p`, when `p` has a site for it.
pub fn apply(op: Op, p: &mut Program, m: &mut Mut<'_>) -> Option<Applied> {
    let how = match op {
        Op::StmtDel => plain(with_cx(p, |p, cx| {
            stmt_local(p, cx, m, 1, |b, rng| {
                b.stmts.remove(rng.below(b.stmts.len()));
            })
        })),
        Op::StmtDup => plain(with_cx(p, |p, cx| {
            stmt_local(p, cx, m, 1, |b, rng| {
                let i = rng.below(b.stmts.len());
                let s = b.stmts[i].clone();
                b.stmts.insert(i + 1, s);
            })
        })),
        Op::StmtSwap => plain(with_cx(p, |p, cx| {
            stmt_local(p, cx, m, 2, |b, rng| {
                let i = rng.below(b.stmts.len() - 1);
                b.stmts.swap(i, i + 1);
            })
        })),
        Op::StmtMove => plain(with_cx(p, |p, cx| {
            stmt_local(p, cx, m, 2, |b, rng| {
                let i = rng.below(b.stmts.len());
                let s = b.stmts.remove(i);
                let mut j = rng.below(b.stmts.len());
                if j >= i {
                    j += 1;
                }
                b.stmts.insert(j, s);
            })
        })),
        Op::StmtSink => plain(with_cx(p, |p, cx| stmt_sink(p, cx, m))),
        Op::StmtHoist => plain(with_cx(p, |p, cx| stmt_hoist(p, cx, m))),
        Op::StmtIf => plain(with_cx(p, |p, cx| stmt_wrap(p, cx, m, Wrap::If))),
        Op::StmtClosure => plain(with_cx(p, |p, cx| stmt_wrap(p, cx, m, Wrap::Closure))),
        Op::StmtSpawn => with_cx(p, |p, cx| stmt_spawn(p, cx, m)).map(Some),
        Op::SpawnBeforeBorrow => with_cx(p, |p, cx| spawn_before_borrow(p, cx, m)).map(Some),
        Op::StmtGuard => with_cx(p, |p, cx| stmt_guard(p, cx, m)).map(Some),
        Op::StmtCopy => plain(with_cx(p, |p, cx| stmt_copy(p, cx, m))),
        Op::StmtToFinally => plain(stmt_copy_into(p, m, Target::Finally)),
        Op::StmtToClause => plain(stmt_copy_into(p, m, Target::Clause)),
        Op::VarRename => plain(with_cx(p, |p, cx| var_rename(p, cx, m))),
        Op::BorrowFlip => plain(with_cx(p, |p, cx| borrow_flip(p, cx, m))),
        Op::MatchFlip => plain(with_cx(p, |p, cx| match_flip(p, cx, m))),
        Op::ExprReplace => plain(with_cx(p, |p, cx| expr_replace(p, cx, m))),
        Op::WriteInsert => with_cx(p, |p, cx| write_insert(p, cx, m)),
        Op::AliasLet => plain(with_cx(p, |p, cx| alias_let(p, cx, m))),
        Op::BorrowLet => plain(with_cx(p, |p, cx| borrow_let(p, cx, m))),
        Op::ElemWrite => with_cx(p, |p, cx| elem_write(p, cx, m)).map(Some),
        Op::ConsumeInsert => with_cx(p, |p, cx| consume_insert(p, cx, m)).map(Some),
        Op::StoreToHelper => with_cx(p, |p, cx| store_to_helper(p, cx, m)).map(Some),
        Op::AssignToReplace => with_cx(p, |p, cx| assign_to_replace(p, cx, m)).map(Some),
        Op::OwnerSwap => with_cx(p, |p, cx| owner_swap(p, cx, m)).map(Some),
        Op::HandlerAttr => handler_attr(p, m).map(|h| Some(h.to_string())),
        Op::DeclAlign => decl_align(p, m).map(|h| Some(h.to_string())),
        Op::ClauseKind => plain(clause_kind(p, m)),
        Op::EffectOpKind => plain(op_kind(p, m)),
        Op::KeepFlip => plain(keep_flip(p, m)),
        Op::MutFlip => plain(mut_flip(p, m)),
        Op::TestFlip => plain(test_flip(p, m)),
        Op::CapBound => with_cx(p, |p, cx| cap_bound(p, cx, m)).map(|h| Some(h.to_string())),
        Op::TparamBound => tparam_bound(p, m).map(|h| Some(h.to_string())),
        Op::TparamDefault => plain(tparam_default(p, m)),
        Op::Ty => ty_mutate(p, m).map(Some),
        Op::TargSwap => plain(targ_swap(p, m)),
        Op::TargBorrow => plain(with_cx(p, |p, cx| targ_borrow(p, cx, m))),
        Op::ItemRename => plain(with_cx(p, |p, cx| item_rename(p, cx, m))),
        Op::BinderRename => {
            with_cx(p, |p, cx| binder_rename(p, cx, m)).map(|h| Some(h.to_string()))
        }
        Op::CarryLocal | Op::CarryParam | Op::CarryCode | Op::CarryOver => {
            let (text, how) = carried(op, &weir::print::program(p), false, &mut m.rng)?;
            *p = weir::Analysis::new("seed.w", &text).into_program().ok()?;
            Some(Some(how))
        }
        Op::SpliceItem => plain(with_cx(p, |p, cx| splice_item(p, cx, m))),
        Op::SpliceStmt => plain(with_cx(p, |p, cx| splice_stmt(p, cx, m))),
    }?;
    Some(Applied { op, how })
}

/// The program `text` after carry operator `op`, and how it applied.
fn carried(op: Op, text: &str, surface: bool, rng: &mut Rng) -> Option<(String, String)> {
    match op {
        Op::CarryLocal => carry::local(text, surface, rng),
        Op::CarryCode => carry::code(text, surface, rng),
        Op::CarryOver => carry::over(text, surface, rng),
        _ => carry::param(text, surface, rng),
    }
}

/// One to three of the carry operators among `ops` on surface program `text`; those that applied.
pub fn carry_surface(text: &mut String, rng: &mut Rng, ops: &[Op]) -> Vec<Applied> {
    let ops: Vec<Op> = ops.iter().copied().filter(|o| o.is_carry()).collect();
    let len = 1 + usize::from(rng.chance(50)) + usize::from(rng.chance(25));
    let mut out = Vec::new();
    for _ in 0..len {
        let Some(&op) = rng.pick(&ops) else { break };
        if let Some((next, how)) = carried(op, text, true, rng) {
            *text = next;
            let how = Some(how);
            out.push(Applied { op, how });
        }
    }
    out
}

/// Applies a chain of `len` operators to `p`, each drawn by weight from `ops` (up to 8 draws
/// until one finds a site); those that applied.
pub fn mutate(p: &mut Program, m: &mut Mut<'_>, len: usize, ops: &[Op]) -> Vec<Applied> {
    let total: u32 = ops.iter().map(|o| o.weight()).sum();
    let mut out = Vec::new();
    for _ in 0..len {
        for _ in 0..8 {
            let mut x = (m.rng.next() % u64::from(total)) as u32;
            let op = *(ops.iter())
                .find(|o| {
                    let hit = x < o.weight();
                    x = x.saturating_sub(o.weight());
                    hit
                })
                .expect("weighted pick");
            if let Some(a) = apply(op, p, m) {
                out.push(a);
                break;
            }
        }
    }
    out
}

// ---------------------------------------------------------------- statement operators

fn stmt_local(
    p: &mut Program,
    cx: &Cx,
    m: &mut Mut<'_>,
    min: usize,
    mut f: impl FnMut(&mut Block, &mut Rng),
) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if b.stmts.len() >= min),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            f(b, rng);
            true
        },
    )
}

/// Moves a statement into a block nested in another unit of its block.
fn stmt_sink(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if !b.stmts.is_empty() && units(b) >= 2),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            let i = rng.below(b.stmts.len());
            let s = b.stmts.remove(i);
            let all = |_: &Block| true;
            let targets: Vec<usize> = (0..units(b))
                .filter(|&j| count_blocks(unit(b, j), &all) > 0)
                .collect();
            let Some(&j) = rng.pick(&targets) else {
                b.stmts.insert(i, s);
                return false;
            };
            let e = unit_mut(b, j);
            let k = rng.below(count_blocks(e, &all));
            nth_block(e, k, &all, |nb| {
                let at = rng.below(nb.stmts.len() + 1);
                nb.stmts.insert(at, s);
            })
            .is_some()
        },
    )
}

/// Moves a statement out of a nested block to just before or after its enclosing unit.
fn stmt_hoist(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let nonempty = |b: &Block| !b.stmts.is_empty();
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if units(b) > 0),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            let targets: Vec<usize> = (0..units(b))
                .filter(|&j| count_blocks(unit(b, j), &nonempty) > 0)
                .collect();
            let Some(&j) = rng.pick(&targets) else {
                return false;
            };
            let e = unit_mut(b, j);
            let k = rng.below(count_blocks(e, &nonempty));
            let Some(s) = nth_block(e, k, &nonempty, |nb| {
                nb.stmts.remove(rng.below(nb.stmts.len()))
            }) else {
                return false;
            };
            let at = if j < b.stmts.len() && rng.chance(50) {
                j + 1
            } else {
                j.min(b.stmts.len())
            };
            b.stmts.insert(at, s);
            true
        },
    )
}

enum Wrap {
    If,
    Closure,
}

/// `s` → `if coin() { s; } else { () }`, or a `let`-bound closure holding `s`, called right
/// away or a few statements later.
fn stmt_wrap(p: &mut Program, cx: &Cx, m: &mut Mut<'_>, how: Wrap) -> bool {
    let name = m.fresh("mzf");
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if b.stmts.iter().any(|s| matches!(s, Stmt::Expr(_)))),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            let cands: Vec<usize> = (0..b.stmts.len())
                .filter(|&i| matches!(b.stmts[i], Stmt::Expr(_)))
                .collect();
            let i = cands[rng.below(cands.len())];
            let s = b.stmts.remove(i);
            match how {
                Wrap::If => {
                    let then = blk(vec![s], None);
                    let els = blk(vec![], Some(ex(ExprKind::Unit)));
                    let coin = call0(Builtin::Coin.name());
                    let e = ex(ExprKind::If(Box::new(coin), then, els));
                    b.stmts.insert(i, Stmt::Expr(e));
                }
                Wrap::Closure => {
                    b.stmts.insert(i, let_stmt(&name, thunk(s)));
                    let later = i + 1 + rng.below(b.stmts.len() - i);
                    let call = if rng.chance(70) { i + 1 } else { later };
                    b.stmts.insert(call, Stmt::Expr(call0(&name)));
                }
            }
            true
        },
    )
}

/// `s` → `c.spawn(|| -> Unit { s; })` on a spawn-like capability in scope (an op taking a thunk);
/// how: the op. The prelude's nurseries are gone with the `Spawn` stack (decision 13500).
fn stmt_spawn(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if !b.stmts.is_empty()),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let i = rng.below(b.stmts.len());
            let mut env = env.to_vec();
            extend_lets(&mut env, b, i, cx);
            let caps: Vec<(String, String)> = (env.iter())
                .filter_map(|bd| {
                    let Holds::Cap(Some(effect)) = &bd.holds else {
                        return None;
                    };
                    let ops = cx.thunk_ops.get(effect)?;
                    Some(ops.iter().map(|o| (bd.name.clone(), o.clone())))
                })
                .flatten()
                .collect();
            if caps.is_empty() {
                return false;
            }
            let s = b.stmts.remove(i);
            let (cap, op) = caps[rng.below(caps.len())].clone();
            how = Some(op.clone());
            let e = ex(ExprKind::Perform {
                cap,
                op,
                args: vec![thunk(s)],
            });
            b.stmts.insert(i, Stmt::Expr(e));
            true
        },
    )
    .then_some(how)?
}

/// `c.op(|| -> Unit { l = k; })` for an op of a capability in scope whose only parameter is a
/// `fn() -> Unit` (spawn-like, a `held` task's hand-over among them; one named `spawn_local` is
/// preferred), `l` a scalar place and `k` its type's least or a large value, before a unit of
/// the block that holds a borrow of `l`'s root (`let q = &x;`, `q = &x`): a task writing what
/// the code after it borrows while the borrow, or a fact through it, is held (how: the op).
fn spawn_before_borrow(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if units(b) > 1),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            let mut env = env.to_vec();
            extend_lets(&mut env, b, at, cx);
            let caps: Vec<(String, String)> = (env.iter())
                .filter_map(|bd| {
                    let Holds::Cap(Some(effect)) = &bd.holds else {
                        return None;
                    };
                    let ops = cx.thunk_ops.get(effect)?;
                    Some(ops.iter().map(|o| (bd.name.clone(), o.clone())))
                })
                .flatten()
                .collect();
            let local: Vec<&(String, String)> =
                caps.iter().filter(|(_, o)| o == "spawn_local").collect();
            let Some((cap, op)) = (if !local.is_empty() && rng.chance(70) {
                rng.pick(&local).copied().cloned()
            } else {
                rng.pick(&caps).cloned()
            }) else {
                return false;
            };
            let held = |e: &Expr| match &e.kind {
                ExprKind::Borrow(_, x) => place_root(x).map(str::to_string),
                ExprKind::Assign(_, r) => match &r.kind {
                    ExprKind::Borrow(_, x) => place_root(x).map(str::to_string),
                    _ => None,
                },
                _ => None,
            };
            let borrowed: BTreeSet<String> =
                (at..units(b)).filter_map(|i| held(unit(b, i))).collect();
            let places: Vec<(Expr, Expr)> = (typed_places(&env, cx).into_iter())
                .filter(|(l, _)| place_root(l).is_some_and(|r| r != "self" && borrowed.contains(r)))
                .filter_map(|(l, t)| Some((l, extreme(&t, rng.chance(50))?)))
                .collect();
            let Some((l, r)) = rng.pick(&places).cloned() else {
                return false;
            };
            let write = ex(ExprKind::Assign(Box::new(l), Box::new(r)));
            let spawn = ex(ExprKind::Perform {
                cap,
                op: op.clone(),
                args: vec![thunk(Stmt::Expr(write))],
            });
            b.stmts.insert(at, Stmt::Expr(spawn));
            how = Some(op);
            true
        },
    )
    .then_some(how)?
}

/// The least (`low`) or a large value of a scalar type `t`, which a fact read through a borrow
/// of the place it is written to likely excludes; `None` for other types.
fn extreme(t: &Ty, low: bool) -> Option<Expr> {
    Some(ex(match t {
        Ty::Int => ExprKind::Int(if low { 0 } else { 1 << 40 }),
        Ty::Bool => ExprKind::Bool(low),
        Ty::Fixed(it) => {
            let max = if it.signed() {
                (1u64 << (it.bits() - 1)) - 1
            } else {
                u64::MAX >> (64 - it.bits())
            };
            ExprKind::IntLit(if low { 0 } else { max }, Some(*it))
        }
        Ty::Float(ft) => {
            let max = match ft {
                FloatTy::F32 => "3.4028235e38",
                FloatTy::F64 => "1.7976931348623157e308",
            };
            ExprKind::FloatLit(if low { "0.0" } else { max }.into(), Some(*ft))
        }
        _ => return None,
    }))
}

/// Puts a statement of a block (moved or copied), or a fresh write, under an `on_abort` guard
/// of another unit of the same block.
fn stmt_guard(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let pl = exprs(p, cx);
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if units(b) >= 1),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let mode = rng.below(3);
            let (content, g) = if mode < 2 && !b.stmts.is_empty() && units(b) >= 2 {
                let c = rng.below(b.stmts.len());
                let mut g = rng.below(units(b) - 1);
                if g >= c {
                    g += 1;
                }
                if mode == 0 {
                    let s = b.stmts.remove(c);
                    if g > c {
                        g -= 1;
                    }
                    how = Some("move");
                    (s, g)
                } else {
                    how = Some("copy");
                    (b.stmts[c].clone(), g)
                }
            } else {
                let g = rng.below(units(b));
                let mut env = env.to_vec();
                extend_lets(&mut env, b, g, cx);
                let Some(w) = fresh_write(&pl, &env, cx, rng) else {
                    return false;
                };
                how = Some("write");
                (Stmt::Expr(w), g)
            };
            let e = unit_mut(b, g);
            if let ExprKind::OnAbort(_, Guard::Block(gb)) = &mut e.kind {
                let at = rng.below(gb.stmts.len() + 1);
                gb.stmts.insert(at, content);
            } else {
                let inner = std::mem::replace(e, ex(ExprKind::Unit));
                *e = ex(ExprKind::OnAbort(
                    Box::new(inner),
                    Guard::Block(blk(vec![content], None)),
                ));
            }
            true
        },
    )
    .then_some(how.map(str::to_string))?
}

/// The blocks `stmt_copy_into` copies into.
enum Target {
    /// Handler `finally`s and drop glue.
    Finally,
    Clause,
}

/// A statement of the user file, copied.
fn any_stmt(p: &Program, rng: &mut Rng) -> Option<Stmt> {
    let stmts: Vec<&Stmt> = walk::nodes(walk::user_bodies(p).map(Child::Block))
        .filter_map(|n| match n {
            Child::Block(b) => Some(&b.stmts),
            Child::Expr(_) => None,
        })
        .flatten()
        .collect();
    rng.pick(&stmts).map(|s| (*s).clone())
}

/// Copies a statement from anywhere in the program into any block.
fn stmt_copy(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let Some(s) = any_stmt(p, &mut m.rng) else {
        return false;
    };
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(_)),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            b.stmts.insert(at, s.clone());
            true
        },
    )
}

/// Copies a statement from anywhere in the program into a `target` block.
fn stmt_copy_into(p: &mut Program, m: &mut Mut<'_>, target: Target) -> bool {
    let Some(s) = any_stmt(p, &mut m.rng) else {
        return false;
    };
    let mut blocks: Vec<&mut Block> = Vec::new();
    match target {
        Target::Finally => {
            for h in p.handlers.iter_mut().filter(|h| user(h.span)) {
                blocks.extend(h.finally.as_mut());
            }
            for st in p.structs.iter_mut().filter(|s| user(s.span)) {
                blocks.extend(st.drop.as_mut().map(|d| &mut d.body));
            }
        }
        Target::Clause => {
            for h in p.handlers.iter_mut().filter(|h| user(h.span)) {
                blocks.extend(h.clauses.iter_mut().map(|c| &mut c.body));
            }
        }
    }
    if blocks.is_empty() {
        return false;
    }
    let k = m.rng.below(blocks.len());
    let b = &mut blocks[k];
    let at = m.rng.below(b.stmts.len() + 1);
    b.stmts.insert(at, s);
    true
}

/// `lhs = rhs` rooted in scope: usually both sides of one type the syntax shows (a local, `*x`
/// for `x: &mut T`, a field of a struct or handler state), else any place and expression.
fn fresh_write(pl: &Exprs, env: &[Bind], cx: &Cx, rng: &mut Rng) -> Option<Expr> {
    let assign = |l: Expr, r: Expr| ex(ExprKind::Assign(Box::new(l), Box::new(r)));
    // Half the time the holder is a borrow: storing a borrow of an inner local into an outer
    // holder is the shape every escape hole takes.
    let places = typed_places(env, cx);
    let holders: Vec<(Expr, Ty)> = (places.iter())
        .filter(|(_, t)| matches!(t, Ty::Borrow(..)))
        .cloned()
        .collect();
    let from = if !holders.is_empty() && rng.chance(50) {
        &holders
    } else {
        &places
    };
    if rng.chance(80)
        && let Some((l, t)) = rng.pick(from).cloned()
        && let Some(r) = typed_value(&t, env, pl, rng)
    {
        return Some(assign(l, r));
    }
    let names = values(env);
    let mut lhs: Vec<Expr> = (pl.places.iter())
        .filter(|e| place_root(e).is_some_and(|r| names.iter().any(|n| n == r)))
        .cloned()
        .collect();
    for n in &names {
        lhs.push(var(n));
        lhs.push(ex(ExprKind::Deref(Box::new(var(n)), Vec::new())));
    }
    let l = rng.pick(&lhs)?.clone();
    let r = if !names.is_empty() && rng.chance(30) {
        let n = &names[rng.below(names.len())];
        ex(ExprKind::Borrow(
            Mutability::of(rng.chance(50)),
            Box::new(var(n)),
        ))
    } else {
        rng.pick(&pl.small).cloned().unwrap_or(ex(ExprKind::Int(0)))
    };
    Some(assign(l, r))
}

/// Writable places of a known type: locals, `*x` behind `&mut`, fields reached directly or
/// through `&mut`, `Ref` or `Box`.
fn typed_places(env: &[Bind], cx: &Cx) -> Vec<(Expr, Ty)> {
    let mut out = Vec::new();
    for b in env {
        let Some(t) = b.value_ty() else { continue };
        if b.name != "self" {
            out.push((var(&b.name), t.clone()));
        }
        let mut st = t;
        if let Ty::Borrow(Mutability::Mut, u, _) = t {
            out.push((
                ex(ExprKind::Deref(Box::new(var(&b.name)), Vec::new())),
                (**u).clone(),
            ));
            st = u;
        } else if let Ty::RRef(_, u) | Ty::Boxed(_, u) = t {
            st = u;
        }
        if let Ty::Named(s, _, args) = st
            && args.is_empty()
            && let Some(fs) = cx.fields.get(s.as_str())
        {
            for (f, ft) in fs {
                out.push((
                    ex(ExprKind::Field(Box::new(var(&b.name)), f.clone())),
                    ft.clone(),
                ));
            }
        }
    }
    out
}

/// A value of type `t`: a local of that type, a borrow of one, a literal, or a small
/// expression of the program typed `t`.
fn typed_value(t: &Ty, env: &[Bind], pl: &Exprs, rng: &mut Rng) -> Option<Expr> {
    let mut c: Vec<Expr> = (env.iter())
        .filter(|b| b.value_ty() == Some(t))
        .map(|b| var(&b.name))
        .collect();
    if let Ty::Borrow(m, u, _) = t {
        let borrows: Vec<Expr> = (env.iter())
            .filter(|b| b.value_ty() == Some(&**u))
            .map(|b| ex(ExprKind::Borrow(*m, Box::new(var(&b.name)))))
            .collect();
        // The innermost local is the one most likely to die first.
        if let Some(last) = borrows.last()
            && rng.chance(50)
        {
            return Some(last.clone());
        }
        c.extend(borrows);
    }
    match t {
        Ty::Int => c.extend([ex(ExprKind::Int(0)), ex(ExprKind::Int(7))]),
        Ty::Bool => c.extend([ex(ExprKind::Bool(false)), ex(ExprKind::Bool(true))]),
        _ => {}
    }
    c.extend(
        pl.typed
            .iter()
            .filter(|(u, _)| u == t)
            .map(|(_, e)| e.clone()),
    );
    rng.pick(&c).cloned()
}

// ---------------------------------------------------------------- expression operators

/// The renameable uses of a node: (slot, is a capability).
fn name_slots(e: &mut Expr) -> Vec<(&mut String, bool)> {
    fn cap_slot<'a>(c: &'a mut CapArg, out: &mut Vec<(&'a mut String, bool)>) {
        match &mut c.kind {
            CapArgKind::Name(n) => out.push((n, true)),
            CapArgKind::Region(n, _) => out.push((n, false)),
        }
    }
    use ExprKind as K;
    let mut out = Vec::new();
    match &mut e.kind {
        K::Var(n) | K::Discard(n) | K::Forget(n) | K::Cancel(n) | K::Resume(n, _) => {
            out.push((n, false))
        }
        K::Destroy { var, caps } => {
            out.push((var, false));
            caps.iter_mut()
                .flatten()
                .for_each(|c| cap_slot(c, &mut out));
        }
        K::Activate { region, .. } => out.push((region, false)),
        K::Perform { cap, .. } | K::Par { cap, .. } => out.push((cap, true)),
        K::Call { caps, .. } | K::With { caps, .. } | K::WithCanon { caps, .. } => {
            caps.iter_mut().for_each(|c| cap_slot(c, &mut out))
        }
        K::New { cap, .. } | K::Dyn { cap, .. } => cap_slot(cap, &mut out),
        K::OnAbort(_, Guard::Canonical(n, _)) => out.push((n, false)),
        K::Unit
        | K::Int(_)
        | K::IntLit(..)
        | K::FloatLit(..)
        | K::Bool(_)
        | K::Char(_)
        | K::Str(_)
        | K::ByteStr(_)
        | K::Const(..)
        | K::StructLit(..)
        | K::Field(..)
        | K::ArrayLit(_)
        | K::Borrow(..)
        | K::Deref(..)
        | K::Assign(..)
        | K::If(..)
        | K::Event(_)
        | K::Loop(..)
        | K::For { .. }
        | K::Block(_)
        | K::Shield(_)
        | K::Within(..)
        | K::Unsafe(_)
        | K::OnAbort(_, Guard::Block(_))
        | K::Closure { .. }
        | K::Binary(..)
        | K::Abort(_)
        | K::Match { .. }
        | K::Return(_)
        | K::Break(..)
        | K::Continue(_)
        | K::Hole(..)
        | K::FieldLoop { .. }
        | K::ReflectField(..)
        | K::Reflect(_)
        | K::VariantMatch { .. }
        | K::ReflectLit { .. }
        | K::ReflectMatch { .. }
        | K::Uninit => {}
    }
    out
}

fn var_rename(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, env| match v {
            ChildMut::Expr(e) => !env.is_empty() && !name_slots(e).is_empty(),
            ChildMut::Block(_) => false,
        },
        &mut |v, env, rng| {
            let ChildMut::Expr(e) = v else { return false };
            let mut slots = name_slots(e);
            let k = rng.below(slots.len());
            let (slot, is_cap) = &mut slots[k];
            let cands: Vec<&Bind> = (env.iter())
                .filter(|b| b.is_cap() == *is_cap && b.name != **slot)
                .collect();
            // Mostly a name of the same type (or effect), which the checker can accept.
            let cur = lookup(env, slot);
            let same: Vec<&Bind> = (cands.iter().copied())
                .filter(|b| cur.is_some_and(|c| c.alike(b)))
                .collect();
            let pool = if !same.is_empty() && rng.chance(80) {
                &same
            } else {
                &cands
            };
            let Some(n) = rng.pick(pool).map(|b| b.name.clone()) else {
                return false;
            };
            **slot = n;
            true
        },
    )
}

/// A borrow's mutability, or a `dyn` literal's `mut`, flipped.
fn borrow_flip(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| {
            matches!(v, ChildMut::Expr(e)
                if matches!(e.kind, ExprKind::Borrow(..) | ExprKind::Dyn { .. }))
        },
        &mut |v, _, _| {
            let ChildMut::Expr(e) = v else { return false };
            let (ExprKind::Borrow(m, _) | ExprKind::Dyn { mutability: m, .. }) = &mut e.kind else {
                return false;
            };
            *m = flipped(*m);
            true
        },
    )
}

fn match_flip(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Expr(e) if matches!(e.kind, ExprKind::Match { .. })),
        &mut |v, _, rng| {
            let ChildMut::Expr(e) = v else { return false };
            let ExprKind::Match {
                mode, scrutinee, ..
            } = &mut e.kind
            else {
                return false;
            };
            *mode = match *mode {
                MatchMode::Borrow(m) if rng.chance(70) => MatchMode::Borrow(flipped(m)),
                MatchMode::Borrow(_) => MatchMode::Value,
                MatchMode::Value if scrutinee.is_place() => {
                    MatchMode::Borrow(Mutability::of(rng.chance(50)))
                }
                MatchMode::Value => return false,
            };
            true
        },
    )
}

fn expr_replace(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let pl = exprs(p, cx);
    if pl.small.len() < 2 {
        return false;
    }
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| match v {
            ChildMut::Expr(e) => !matches!(e.kind, ExprKind::Closure { .. }) && !has_block(e),
            ChildMut::Block(_) => false,
        },
        &mut |v, _, rng| {
            let ChildMut::Expr(e) = v else { return false };
            let r = &pl.small[rng.below(pl.small.len())];
            if weir::print::expr(r) == weir::print::expr(e) {
                return false;
            }
            *e = r.clone();
            true
        },
    )
}

/// Inserts `lhs = rhs` at a statement position, or before a match arm's value (between the
/// payload borrow and its use; how: `arm`).
fn write_insert(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<Option<String>> {
    let pl = exprs(p, cx);
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| match v {
            ChildMut::Block(_) => true,
            ChildMut::Expr(e) => matches!(&e.kind, ExprKind::Match { arms, .. }
                if arms.iter().any(|a| !matches!(a.body.kind, ExprKind::Block(_)))),
        },
        &mut |v, env, rng| {
            let mut env = env.to_vec();
            match v {
                ChildMut::Block(b) => {
                    let at = rng.below(b.stmts.len() + 1);
                    extend_lets(&mut env, b, at, cx);
                    let Some(w) = fresh_write(&pl, &env, cx, rng) else {
                        return false;
                    };
                    b.stmts.insert(at, Stmt::Expr(w));
                    how = Some(None);
                }
                ChildMut::Expr(e) => {
                    let ExprKind::Match { arms, .. } = &mut e.kind else {
                        return false;
                    };
                    let open: Vec<usize> = (0..arms.len())
                        .filter(|&i| !matches!(arms[i].body.kind, ExprKind::Block(_)))
                        .collect();
                    let a = &mut arms[open[rng.below(open.len())]];
                    let binders = a.pats.iter().flat_map(|p| &p.binders);
                    env.extend(binders.map(|(n, _)| val(n)));
                    let Some(w) = fresh_write(&pl, &env, cx, rng) else {
                        return false;
                    };
                    let body = std::mem::replace(&mut a.body, ex(ExprKind::Unit));
                    a.body = ex(ExprKind::Block(blk(vec![Stmt::Expr(w)], Some(body))));
                    how = Some(Some("arm".to_string()));
                }
            }
            true
        },
    )
    .then_some(how)?
}

/// Instantiates a generic call at a borrow of one of its type arguments, borrowing the
/// arguments of that type (or every place argument): `f<T>(x)` → `f<&mut T>(&mut x)`.
fn targ_borrow(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Expr(e) if matches!(&e.kind, ExprKind::Call { targs, .. } if !targs.is_empty())),
        &mut |v, env, rng| {
            let ChildMut::Expr(e) = v else { return false };
            let ExprKind::Call { targs, args, .. } = &mut e.kind else {
                return false;
            };
            let j = rng.below(targs.len());
            let t = targs[j].0.clone();
            let mutable = Mutability::of(rng.chance(60));
            targs[j].0 = Ty::Borrow(mutable, Box::new(t.clone()), None);
            let typed: Vec<usize> = (0..args.len())
                .filter(|&i| shallow_ty(&args[i], env, cx).as_ref() == Some(&t))
                .collect();
            let pick: Vec<usize> = if typed.is_empty() {
                (0..args.len()).filter(|&i| args[i].is_place()).collect()
            } else {
                typed
            };
            for i in pick {
                let a = std::mem::replace(&mut args[i], ex(ExprKind::Unit));
                args[i] = ex(ExprKind::Borrow(mutable, Box::new(a)));
            }
            true
        },
    )
}

fn var_uses(e: &Expr) -> Vec<&str> {
    (walk::nodes([Child::Expr(e)]))
        .filter_map(|n| match n {
            Child::Expr(Expr {
                kind: ExprKind::Var(v),
                ..
            }) => Some(v.as_str()),
            Child::Expr(_) | Child::Block(_) => None,
        })
        .collect()
}

/// Replaces the `k`-th use of `old` (every use when `k` is `None`) in `e` with `new`.
fn replace_uses(e: &mut Expr, old: &str, new: &str, k: Option<usize>) {
    let mut i = 0;
    walk::walk_mut(ChildMut::Expr(e), &mut |n| {
        if let ChildMut::Expr(e) = n
            && let ExprKind::Var(v) = &mut e.kind
            && v == old
        {
            if k.is_none_or(|k| k == i) {
                *v = new.to_string();
            }
            i += 1;
        }
    });
}

/// `let b = &x;` (or `&mut x`) for a local `x` in scope, read through (`let u = *b;`) a few
/// statements later, so a borrow lives across code other operators then edit.
fn borrow_let(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let (b_name, u_name) = (m.fresh("mzb"), m.fresh("mzu"));
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(_)),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            let mut env = env.to_vec();
            extend_lets(&mut env, b, at, cx);
            let names: Vec<String> = values(&env).into_iter().filter(|n| n != "self").collect();
            let Some(x) = rng.pick(&names).cloned() else {
                return false;
            };
            let borrow = ex(ExprKind::Borrow(
                Mutability::of(rng.chance(40)),
                Box::new(var(&x)),
            ));
            b.stmts.insert(at, let_stmt(&b_name, borrow));
            if rng.chance(70) {
                let read = ex(ExprKind::Deref(Box::new(var(&b_name)), Vec::new()));
                let use_at = at + 1 + rng.below(b.stmts.len() - at);
                b.stmts.insert(use_at, let_stmt(&u_name, read));
            }
            true
        },
    )
}

/// After `let e = f(&v, …)` where `f` lends elements of `v`'s storage (a result declared
/// `&{v[i]}`, `buf_ref`, `buf_mut`, `buf_slice`), inserts `let w = g(…, &mut v, …);` at a later
/// statement position, `g` any function taking an `&mut` of `v`'s type (`buf_pop`, `buf_push`,
/// `buf_replace`, a user helper): a copy of a call of `g` in the program with `&mut v` in that
/// argument, or `g(&mut v)` when that is its only parameter and it takes no capability. So the
/// element borrow lives across a call that may move, shrink or only write its storage (how:
/// `g`'s name).
fn elem_write(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let name = m.fresh("mzw");
    let mut calls: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    each_node_mut(p, &mut |n| {
        if let ChildMut::Expr(e) = n
            && let ExprKind::Call { callee, .. } = &e.kind
        {
            calls.entry(callee.clone()).or_default().push(e.clone());
        }
    });
    let lent = |s: &Stmt| lent_by(cx, s);
    let buildable = |w: &Writer| calls.contains_key(&w.name) || (w.arity == 1 && w.caps == 0);
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if b.stmts.iter().any(|s| lent(s).is_some())),
        &mut |v, _, rng| {
            let ChildMut::Block(b) = v else { return false };
            let sites: Vec<usize> = (0..b.stmts.len())
                .filter(|&i| lent(&b.stmts[i]).is_some())
                .collect();
            let i = sites[rng.below(sites.len())];
            let Some(Lent {
                lender: l,
                place,
                targs,
            }) = lent(&b.stmts[i])
            else {
                return false;
            };
            let ws: Vec<&Writer> = (cx.writers.get(&l.storage).into_iter().flatten())
                .filter(|w| buildable(w))
                .collect();
            let Some(w) = rng.pick(&ws) else {
                return false;
            };
            let mut call = match calls.get(&w.name) {
                Some(cs) => cs[rng.below(cs.len())].clone(),
                None => ex(ExprKind::Call {
                    callee: w.name.clone(),
                    targs: vec![],
                    caps: vec![],
                    args: vec![ex(ExprKind::Unit)],
                }),
            };
            let ExprKind::Call {
                targs: wt, args, ..
            } = &mut call.kind
            else {
                return false;
            };
            if args.len() != w.arity {
                return false;
            }
            args[w.param] = ex(ExprKind::Borrow(Mutability::Mut, Box::new(place)));
            if w.tparams == l.tparams {
                *wt = targs;
            }
            let at = i + 1 + rng.below(b.stmts.len() - i);
            b.stmts.insert(at, let_stmt(&name, call));
            how = Some(w.name.clone());
            true
        },
    )
    .then_some(how)?
}

/// A `let` whose initialiser calls a lender: the lender, the storage place the call lends
/// from, and the call's type arguments.
struct Lent<'c> {
    lender: &'c Lender,
    place: Expr,
    targs: Vec<(Ty, Span)>,
}

fn lent_by<'c>(cx: &'c Cx, s: &Stmt) -> Option<Lent<'c>> {
    let Stmt::Let {
        init:
            Expr {
                kind:
                    ExprKind::Call {
                        callee,
                        targs,
                        args,
                        ..
                    },
                ..
            },
        ..
    } = s
    else {
        return None;
    };
    let lender = cx.lenders.get(callee)?;
    let place = match &args.get(lender.param)?.kind {
        ExprKind::Borrow(_, x) => (**x).clone(),
        ExprKind::Var(_) => ex(ExprKind::Deref(
            Box::new(args[lender.param].clone()),
            Vec::new(),
        )),
        _ => return None,
    };
    Some(Lent {
        lender,
        place,
        targs: targs.clone(),
    })
}

/// Ends a value early: `let m = x;` (a move), `destroy x;` or `forget x;` at a statement
/// position where `x` (a local, or a field of `self`) is in scope.
fn consume_insert(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let name = m.fresh("mzm");
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(_)),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            let mut env = env.to_vec();
            extend_lets(&mut env, b, at, cx);
            let mut places: Vec<Expr> = (values(&env).iter())
                .filter(|n| *n != "self")
                .map(|n| var(n))
                .collect();
            let is_self = |e: &Expr| matches!(&e.kind, ExprKind::Var(n) if n == "self");
            places.extend(
                (typed_places(&env, cx).into_iter())
                    .map(|(e, _)| e)
                    .filter(|e| matches!(&e.kind, ExprKind::Field(s, _) if is_self(s))),
            );
            let Some(x) = rng.pick(&places).cloned() else {
                return false;
            };
            let (s, h) = match (&x.kind, rng.below(3)) {
                (ExprKind::Var(n), 1) => (
                    Stmt::Expr(ex(ExprKind::Destroy {
                        caps: None,
                        var: n.clone(),
                    })),
                    "destroy",
                ),
                (ExprKind::Var(n), 2) => (Stmt::Expr(ex(ExprKind::Forget(n.clone()))), "forget"),
                _ => (let_stmt(&name, x), "move"),
            };
            b.stmts.insert(at, s);
            how = Some(h.to_string());
            true
        },
    )
    .then_some(how)?
}

/// A store whose types the syntax shows, as a fresh helper's parameters: the argument lending
/// the holder, the holder's type, the stored value's type, and the field stored into (`None`
/// for a helper storing through its `&mut` parameter); `form` names the form.
struct Store {
    holder: Expr,
    holder_ty: Ty,
    value_ty: Ty,
    field: Option<String>,
    form: &'static str,
}

/// The helper forms of a store: for `b.f = e`, `b`'s (an `&mut T` or a struct `T`, not handler
/// state, which no parameter can type) and `&mut b.f`'s; for `*b = e`, `b`'s (an `&mut T`).
fn stores_of(e: &Expr, env: &[Bind], cx: &Cx) -> Vec<Store> {
    let ExprKind::Assign(lhs, _) = &e.kind else {
        return vec![];
    };
    let mut out = Vec::new();
    match &lhs.kind {
        ExprKind::Field(b, f) => {
            let holder = match shallow_ty(b, env, cx) {
                Some(Ty::Borrow(Mutability::Mut, t, _)) => Some(((**b).clone(), *t)),
                Some(t @ Ty::Named(..)) => {
                    Some((ex(ExprKind::Borrow(Mutability::Mut, b.clone())), t))
                }
                _ => None,
            };
            if let Some((holder, holder_ty)) = holder
                && let Ty::Named(s, None, args) = &holder_ty
                && args.is_empty()
                && !cx.handler_effect.contains_key(s.as_str())
                && let Some((_, value_ty)) =
                    (cx.fields.get(s.as_str())).and_then(|fs| fs.iter().find(|(n, _)| n == f))
            {
                out.push(Store {
                    value_ty: value_ty.clone(),
                    holder,
                    holder_ty,
                    field: Some(f.clone()),
                    form: "holder",
                });
            }
            if let Some(t) = shallow_ty(lhs, env, cx) {
                out.push(Store {
                    holder: ex(ExprKind::Borrow(Mutability::Mut, lhs.clone())),
                    holder_ty: t.clone(),
                    value_ty: t,
                    field: None,
                    form: "place",
                });
            }
        }
        ExprKind::Deref(b, caps) if caps.is_empty() => {
            if let Some(Ty::Borrow(Mutability::Mut, t, _)) = shallow_ty(b, env, cx) {
                out.push(Store {
                    holder: (**b).clone(),
                    holder_ty: (*t).clone(),
                    value_ty: *t,
                    field: None,
                    form: "holder",
                });
            }
        }
        _ => {}
    }
    out
}

fn param(name: &str, ty: Ty) -> Param {
    Param {
        name: name.to_string(),
        ty,
        held: false,
        keep: false,
        group: None,
        mutable: false,
        out: false,
        span: Span::default(),
        ty_span: Span::default(),
    }
}

/// A store `b.f = e` (or `*b = e`) → `mzsN(b, e)` (`&mut b` for a struct `b`) with a fresh
/// `fn mzsN(h: &mut T, x: U) -> Unit { h.f = x }` (or `{ *h = x }`), or `b.f = e` →
/// `mzsN(&mut b.f, e)` with `{ *h = x }`: the store moves into a callee, so what it stores
/// reaches the holder through the call's write-back, from wherever the call stands (a clause,
/// `finally`, glue). How: `holder` or `place`.
fn store_to_helper(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let name = m.fresh("mzs");
    let mut helper = None;
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, env| {
            matches!(v, ChildMut::Expr(e)
                if matches!(e.kind, ExprKind::Assign(..)) && !stores_of(e, env, cx).is_empty())
        },
        &mut |v, env, rng| {
            let ChildMut::Expr(e) = v else { return false };
            let mut forms = stores_of(e, env, cx);
            if forms.is_empty() {
                return false;
            }
            let st = forms.swap_remove(rng.below(forms.len()));
            let ExprKind::Assign(_, rhs) = std::mem::replace(&mut e.kind, ExprKind::Unit) else {
                return false;
            };
            e.kind = ExprKind::Call {
                callee: name.clone(),
                targs: vec![],
                caps: vec![],
                args: vec![st.holder, *rhs],
            };
            let lhs = match st.field {
                Some(f) => ExprKind::Field(Box::new(var("h")), f),
                None => ExprKind::Deref(Box::new(var("h")), vec![]),
            };
            let store = ExprKind::Assign(Box::new(ex(lhs)), Box::new(var("x")));
            // A brand names a binder of the caller, which the helper cannot see: its parameters
            // are unbranded, and the call brands them with what it is passed (R-Home clause 6).
            let holder_ty = Ty::Borrow(Mutability::Mut, Box::new(st.holder_ty.unbranded()), None);
            helper = Some(FnDecl {
                public: false,
                evaluable: weir::syntax::Evaluable::Implied,
                is_unsafe: false,
                export: None,
                test: false,
                inline: None,
                name: name.clone(),
                caps: vec![],
                params: vec![param("h", holder_ty), param("x", st.value_ty.unbranded())],
                ret: Ty::Unit,
                ret_span: Span::default(),
                limit: None,
                limit_span: Span::default(),
                requires: vec![],
                ensures: vec![],
                body: blk(vec![], Some(ex(store))),
                span: Span::default(),
                tparams: vec![],
            });
            how = Some(st.form.to_string());
            true
        },
    );
    let mut f = helper?;
    f.span = new_item_span(first_new_item(p));
    p.fns.push(f);
    how
}

/// `l = r` → `{ let mzoN = replace(&mut l, r); destroy mzoN }`, or `forget mzoN`, or the `let`
/// alone: the store as a swap handing the old value out, which no assignment rule sees (how:
/// what ends the old value).
fn assign_to_replace(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let name = m.fresh("mzo");
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| {
            matches!(v, ChildMut::Expr(e)
                if matches!(&e.kind, ExprKind::Assign(l, _) if l.is_place()))
        },
        &mut |v, _, rng| {
            let ChildMut::Expr(e) = v else { return false };
            if !matches!(e.kind, ExprKind::Assign(..)) {
                return false;
            }
            let ExprKind::Assign(l, r) = std::mem::replace(&mut e.kind, ExprKind::Unit) else {
                return false;
            };
            let swap = ex(ExprKind::Call {
                callee: Builtin::Replace.name().to_string(),
                targs: vec![],
                caps: vec![],
                args: vec![ex(ExprKind::Borrow(Mutability::Mut, l)), *r],
            });
            let (end, h) = match rng.below(5) {
                0 => (ExprKind::Forget(name.clone()), "forget"),
                1 => (ExprKind::Unit, "let"),
                _ => (
                    ExprKind::Destroy {
                        caps: None,
                        var: name.clone(),
                    },
                    "destroy",
                ),
            };
            e.kind = ExprKind::Block(blk(vec![let_stmt(&name, swap)], Some(ex(end))));
            how = Some(h.to_string());
            true
        },
    )
    .then_some(how)?
}

/// The owners in scope by name, innermost first: each local or parameter whose syntax shows it
/// holds or borrows an owner (`let a = pool[al]()`, `p: &mut Pool`), with its class and whether
/// it holds the owner itself.
fn owners_in(env: &[Bind]) -> Vec<(String, RegionClass, bool)> {
    (values(env).into_iter())
        .filter_map(|n| {
            let (class, own) = match lookup(env, &n)?.value_ty()? {
                Ty::Owner(c, ..) => (*c, true),
                Ty::Borrow(Mutability::Mut, t, _) => match &**t {
                    Ty::Owner(c, ..) => (*c, false),
                    _ => return None,
                },
                _ => return None,
            };
            Some((n, class, own))
        })
        .collect()
}

/// An owner place overwritten with another owner of its class at a statement position: `a =
/// b;`, `*m = b;` for `m` borrowing an owner, through `replace` (`{ let mzwN = replace(&mut a,
/// b); destroy mzwN }`), or through a fresh generic `fn mzwN<T>(p: &mut T, v: T) -> T`. The
/// other owner is another owner local, or a new one from an `Alloc` in scope. A branded place
/// admits only its own owner, so each is W-Type (core.md W-Type clauses 2, 10, R-Owner clause
/// 1). How: `assign`, `replace` or `generic`.
fn owner_swap(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<String> {
    let name = m.fresh("mzw");
    let mut helper = None;
    let mut how = None;
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, env| {
            let ChildMut::Block(b) = v else { return false };
            let mut env = env.to_vec();
            extend_lets(&mut env, b, b.stmts.len(), cx);
            !owners_in(&env).is_empty()
        },
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            let mut env = env.to_vec();
            extend_lets(&mut env, b, at, cx);
            let owners = owners_in(&env);
            let Some((x, class, own)) = rng.pick(&owners).cloned() else {
                return false;
            };
            let mut others: Vec<Expr> = (owners.iter())
                .filter(|(n, c, o)| *o && *c == class && *n != x)
                .map(|(n, ..)| var(n))
                .collect();
            let alloc = (env.iter().rev())
                .find(|c| matches!(&c.holds, Holds::Cap(Some(e)) if e == "Alloc"))
                .map(|c| c.name.clone());
            if let Some(al) = alloc {
                let make = match class {
                    RegionClass::Arena => Builtin::Arena,
                    RegionClass::Tracked => Builtin::TrackedArena,
                    RegionClass::Pool => Builtin::Pool,
                };
                others.push(ex(ExprKind::Call {
                    callee: make.name().to_string(),
                    targs: vec![],
                    caps: vec![CapArg {
                        kind: CapArgKind::Name(al),
                        span: Span::default(),
                    }],
                    args: vec![],
                }));
            }
            let Some(other) = rng.pick(&others).cloned() else {
                return false;
            };
            let place = match own {
                true => var(&x),
                false => ex(ExprKind::Deref(Box::new(var(&x)), vec![])),
            };
            let borrow = ex(ExprKind::Borrow(Mutability::Mut, Box::new(place.clone())));
            let swapped = |callee: String| {
                let call = ex(ExprKind::Call {
                    callee,
                    targs: vec![],
                    caps: vec![],
                    args: vec![borrow.clone(), other.clone()],
                });
                let end = ExprKind::Destroy {
                    caps: None,
                    var: name.clone(),
                };
                ex(ExprKind::Block(blk(
                    vec![let_stmt(&name, call)],
                    Some(ex(end)),
                )))
            };
            let (e, h) = match rng.below(3) {
                0 => (
                    ex(ExprKind::Assign(Box::new(place), Box::new(other.clone()))),
                    "assign",
                ),
                1 => (swapped(Builtin::Replace.name().to_string()), "replace"),
                _ => {
                    let t = Ty::Param("T".into());
                    let replace = ex(ExprKind::Call {
                        callee: Builtin::Replace.name().to_string(),
                        targs: vec![],
                        caps: vec![],
                        args: vec![var("p"), var("v")],
                    });
                    helper = Some(FnDecl {
                        public: false,
                        evaluable: weir::syntax::Evaluable::Implied,
                        is_unsafe: false,
                        export: None,
                        test: false,
                        inline: None,
                        name: name.clone(),
                        caps: vec![],
                        params: vec![
                            param("p", Ty::Borrow(Mutability::Mut, Box::new(t.clone()), None)),
                            param("v", t.clone()),
                        ],
                        ret: t,
                        ret_span: Span::default(),
                        limit: None,
                        limit_span: Span::default(),
                        requires: vec![],
                        ensures: vec![],
                        body: blk(vec![], Some(replace)),
                        span: Span::default(),
                        tparams: vec![TypeParam {
                            name: "T".into(),
                            bound: TypeBoundDecl::default(),
                            default: None,
                            span: Span::default(),
                        }],
                    });
                    (swapped(name.clone()), "generic")
                }
            };
            b.stmts.insert(at, Stmt::Expr(e));
            how = Some(h.to_string());
            true
        },
    );
    if let Some(mut f) = helper {
        f.span = new_item_span(first_new_item(p));
        p.fns.push(f);
    }
    how
}

/// `let a = x;` before a unit using `x`, which then uses `a` (once, throughout the unit, or
/// throughout the rest of the block).
fn alias_let(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let name = m.fresh("mza");
    at_site(
        p,
        cx,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(b) if units(b) > 0),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let i = rng.below(units(b));
            let mut env = env.to_vec();
            extend_lets(&mut env, b, i, cx);
            let scope = values(&env);
            let uses: Vec<&str> = (var_uses(unit(b, i)).into_iter())
                .filter(|n| scope.iter().any(|s| s == n))
                .collect();
            let Some(x) = rng.pick(&uses).map(|x| x.to_string()) else {
                return false;
            };
            let n_uses = uses.iter().filter(|u| **u == x).count();
            let mode = rng.below(3);
            b.stmts
                .insert(i.min(b.stmts.len()), let_stmt(&name, var(&x)));
            match mode {
                0 => replace_uses(unit_mut(b, i + 1), &x, &name, Some(rng.below(n_uses))),
                1 => replace_uses(unit_mut(b, i + 1), &x, &name, None),
                _ => {
                    for j in i + 1..units(b) {
                        replace_uses(unit_mut(b, j), &x, &name, None);
                    }
                }
            }
            true
        },
    )
}

// ---------------------------------------------------------------- declaration operators

const KINDS: [Kind; 6] = [
    Kind::Tail,
    Kind::Fallible,
    Kind::Raise,
    Kind::Terminal,
    Kind::Linear,
    Kind::Once,
];

fn handler_attr(p: &mut Program, m: &mut Mut<'_>) -> Option<&'static str> {
    let mut hs: Vec<&mut HandlerDecl> = p.handlers.iter_mut().filter(|h| user(h.span)).collect();
    if hs.is_empty() {
        return None;
    }
    let k = m.rng.below(hs.len());
    let a = &mut hs[k].attrs;
    Some(match m.rng.below(5) {
        0 => {
            a.recv = if a.recv == Recv::Shared {
                Recv::Excl
            } else {
                Recv::Shared
            };
            "shared"
        }
        1 => {
            a.policy = if a.policy == Policy::Strict {
                Policy::Any
            } else {
                Policy::Strict
            };
            "strict"
        }
        2 => {
            a.dispatch = if a.dispatch == Dispatch::Cross {
                Dispatch::Same
            } else {
                Dispatch::Cross
            };
            "cross"
        }
        3 => {
            a.fix = !a.fix;
            "fix"
        }
        _ => {
            a.destr = if a.destr == Destr::Forget {
                Destr::Destruct
            } else {
                Destr::Forget
            };
            "destruct"
        }
    })
}

/// A user struct's or enum's `align(N)` added, changed or removed (systems.md §19). `N` stays
/// a power of two W-Align admits, so the verdict stands (no other rule reads it) and only the
/// layout moves: an accepted mutant runs with its values at other offsets, strides and
/// alignments.
fn decl_align(p: &mut Program, m: &mut Mut<'_>) -> Option<&'static str> {
    let structs = (p.structs.iter_mut())
        .filter(|s| user(s.span))
        .map(|s| &mut s.align);
    let enums = (p.enums.iter_mut())
        .filter(|e| user(e.span))
        .map(|e| &mut e.align);
    let mut slots: Vec<&mut Option<Align>> = structs.chain(enums).collect();
    if slots.is_empty() {
        return None;
    }
    let k = m.rng.below(slots.len());
    let a = slots.swap_remove(k);
    if a.is_some() && m.rng.chance(30) {
        *a = None;
        return Some("remove");
    }
    let how = if a.is_some() { "change" } else { "add" };
    let n = if m.rng.chance(10) {
        Align::MAX
    } else {
        1 << m.rng.below(9)
    };
    *a = Some(Align {
        n,
        span: Span::default(),
    });
    Some(how)
}

/// Mostly the kind one conformance step away (a handler may implement `raise` as `terminal`,
/// `fallible` as `tail`, `once` as `linear`), in either direction; else any other kind.
fn other_kind(k: Kind, rng: &mut Rng) -> Kind {
    if rng.chance(70) {
        return match k {
            Kind::Tail => Kind::Fallible,
            Kind::Fallible => Kind::Tail,
            Kind::Raise => Kind::Terminal,
            Kind::Terminal => Kind::Raise,
            Kind::Linear => Kind::Once,
            Kind::Once => Kind::Linear,
        };
    }
    let others: Vec<Kind> = KINDS.into_iter().filter(|o| *o != k).collect();
    others[rng.below(others.len())]
}

fn clause_kind(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut cs: Vec<_> = (p.handlers.iter_mut().filter(|h| user(h.span)))
        .flat_map(|h| h.clauses.iter_mut())
        .collect();
    if cs.is_empty() {
        return false;
    }
    let k = m.rng.below(cs.len());
    let c = &mut cs[k];
    c.kind = other_kind(c.kind, &mut m.rng);
    if c.kind.suspends() && c.cont.is_none() {
        c.cont = Some("mzk".to_string());
    } else if !c.kind.suspends() {
        c.cont = None;
    }
    true
}

fn op_kind(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut os: Vec<_> = (p.effects.iter_mut().filter(|e| user(e.span)))
        .flat_map(|e| e.ops.iter_mut())
        .collect();
    if os.is_empty() {
        return false;
    }
    let k = m.rng.below(os.len());
    os[k].kind = other_kind(os[k].kind, &mut m.rng);
    true
}

/// `keep` toggled on a borrow parameter of an effect's own op: a clause that may store what it
/// borrows, or one that may store nothing it borrows.
fn keep_flip(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut ps: Vec<&mut Param> = (p.effects.iter_mut().filter(|e| user(e.span)))
        .flat_map(|e| {
            let n = e.inherited();
            e.ops.iter_mut().skip(n)
        })
        .flat_map(|o| o.params.iter_mut())
        .filter(|q| matches!(q.ty, Ty::Borrow(..)))
        .collect();
    if ps.is_empty() {
        return false;
    }
    let k = m.rng.below(ps.len());
    ps[k].keep = !ps[k].keep;
    true
}

/// `mut` toggled on a handler field: state its clauses and `finally` may, or may not, write.
fn mut_flip(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut fs: Vec<&mut Param> = (p.handlers.iter_mut().filter(|h| user(h.span)))
        .flat_map(|h| h.fields.iter_mut())
        .collect();
    if fs.is_empty() {
        return false;
    }
    let k = m.rng.below(fs.len());
    fs[k].mutable = !fs[k].mutable;
    true
}

/// Toggles `#[test]` on a user function that is not `pub`: a test is a root (W-Root), so its
/// capabilities become the root's and its shape is checked (decision 1050).
fn test_flip(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut fs: Vec<&mut FnDecl> = (p.fns.iter_mut())
        .filter(|f| user(f.span) && !f.public)
        .collect();
    if fs.is_empty() {
        return false;
    }
    let k = m.rng.below(fs.len());
    fs[k].test = !fs[k].test;
    true
}

fn cap_bound(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<&'static str> {
    let mut cs: Vec<&mut CapParam> = (p.fns.iter_mut().filter(|f| user(f.span)))
        .flat_map(|f| f.caps.iter_mut())
        .collect();
    if cs.is_empty() {
        return None;
    }
    let k = m.rng.below(cs.len());
    let c = &mut cs[k];
    let rng = &mut m.rng;
    let b = &mut c.bound;
    Some(match rng.below(4) {
        0 => {
            let a = BoundAttr::ALL[rng.below(BoundAttr::ALL.len())];
            if let Some(i) = b.attrs.iter().position(|x| *x == a) {
                b.attrs.remove(i);
            } else {
                b.attrs.push(a);
                b.attrs
                    .sort_by_key(|x| BoundAttr::ALL.iter().position(|y| y == x));
            }
            a.keyword()
        }
        1 => {
            let o = BoundOptIn::ALL[rng.below(BoundOptIn::ALL.len())];
            if let Some(i) = b.opt_in.iter().position(|x| *x == o) {
                b.opt_in.remove(i);
            } else {
                b.opt_in.push(o);
            }
            o.keyword()
        }
        2 => {
            let ops = cx.effect_ops.get(&c.effect)?;
            let op = rng.pick(ops)?.clone();
            match b.kinds.iter().position(|(o, _)| *o == op) {
                Some(i) if rng.chance(30) => {
                    b.kinds.remove(i);
                }
                Some(i) => b.kinds[i].1 = other_kind(b.kinds[i].1, rng),
                None => b.kinds.push((op, KINDS[rng.below(KINDS.len())])),
            }
            "kind"
        }
        _ => {
            b.row = match b.row.take() {
                Some(mut r) if !r.is_empty() && rng.chance(60) => {
                    r.remove(rng.below(r.len()));
                    Some(r)
                }
                Some(_) => None,
                None => Some(vec![]),
            };
            "row"
        }
    })
}

/// Calls `f` with every type parameter list of the user file.
fn with_tparams(p: &mut Program, f: &mut dyn FnMut(&mut Vec<TypeParam>)) {
    for mut it in user_items(p) {
        if let Some(tps) = it.tparams() {
            f(tps);
        }
    }
}

fn tparam_bound(p: &mut Program, m: &mut Mut<'_>) -> Option<&'static str> {
    let mut n = 0;
    with_tparams(p, &mut |tps| n += TypeParam::types(tps).count());
    if n == 0 {
        return None;
    }
    let mut k = m.rng.below(n);
    let rng = &mut m.rng;
    let mut what = None;
    with_tparams(p, &mut |tps| {
        for tp in tps.iter_mut().filter(|t| t.bound.sort == ParamSort::Type) {
            if k == 0 {
                let b = &mut tp.bound;
                what = Some(match rng.below(5) {
                    0 => {
                        b.copy = !b.copy;
                        "copy"
                    }
                    1 => {
                        b.portable = !b.portable;
                        "portable"
                    }
                    2 => {
                        b.fix = !b.fix;
                        "fix"
                    }
                    3 => {
                        let opts = [
                            None,
                            Some(Destr::Forget),
                            Some(Destr::Destruct),
                            Some(Destr::Linear),
                        ];
                        let cur = b.destr;
                        let others: Vec<_> = opts.into_iter().filter(|o| *o != cur).collect();
                        b.destr = others[rng.below(others.len())];
                        "destr"
                    }
                    _ => {
                        b.drops = match b.drops.take() {
                            Some(mut d) if !d.is_empty() => {
                                d.remove(rng.below(d.len()));
                                Some(d)
                            }
                            Some(_) => None,
                            None => Some(vec![]),
                        };
                        "drops"
                    }
                });
            }
            k = k.wrapping_sub(1);
        }
    });
    what
}

/// Sets a type parameter's default to one of its list's parameters (itself included), or
/// removes it.
fn tparam_default(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let mut n = 0;
    with_tparams(p, &mut |tps| n += tps.len());
    if n == 0 {
        return false;
    }
    let mut k = m.rng.below(n);
    let rng = &mut m.rng;
    let mut done = false;
    with_tparams(p, &mut |tps| {
        if k < tps.len() && !done {
            let names: Vec<String> = tps.iter().map(|t| t.name.clone()).collect();
            let tp = &mut tps[k];
            tp.default = if tp.default.is_some() && rng.chance(40) {
                None
            } else {
                let n = &names[rng.below(k + 1)];
                Some((Ty::Param(n.clone()), Span::default()))
            };
            done = true;
        }
        k = k.wrapping_sub(tps.len());
    });
    done
}

/// One random type node of the user file (subterms included), mutated in place; how: the
/// edit and where the type is written.
fn ty_mutate(p: &mut Program, m: &mut Mut<'_>) -> Option<String> {
    let pool = types(p);
    let mut n = 0;
    each_ty(p, &mut |t, _| n += ty_nodes(t));
    if n == 0 {
        return None;
    }
    let mut k = m.rng.below(n);
    let rng = &mut m.rng;
    let (mut reached, mut how) = (false, None);
    each_ty(p, &mut |t, pos| {
        if reached {
            return;
        }
        let here = ty_nodes(t);
        if k >= here {
            k -= here;
            return;
        }
        reached = true;
        let mut f = Some(|t: &mut Ty| retype(t, &pool, rng));
        how = (nth_ty_node(t, &mut k, &mut f).flatten())
            .map(|r| format!("{}-{}", r.name(), pos.name()));
    });
    how
}

/// A type edit.
#[derive(Clone, Copy)]
enum Retype {
    /// Another type of the program.
    Replace,
    /// An entry of an owner's release list dropped or added.
    List,
    /// A borrow's mutability flipped.
    Mut,
    Region,
    /// One pointer or borrow head for another.
    Head,
    /// A named type as one of its own arguments.
    Nest,
    Portable,
    /// Wrapped in `Option`, `Rc` or a borrow.
    Wrap,
}

impl Retype {
    fn name(self) -> &'static str {
        match self {
            Retype::Replace => "replace",
            Retype::List => "list",
            Retype::Mut => "mut",
            Retype::Region => "region",
            Retype::Head => "head",
            Retype::Nest => "nest",
            Retype::Portable => "portable",
            Retype::Wrap => "wrap",
        }
    }
}

fn retype(t: &mut Ty, pool: &Types, rng: &mut Rng) -> Option<Retype> {
    let mut how = vec![Retype::Replace];
    match t {
        Ty::Owner(..) => how.extend([Retype::List, Retype::List]),
        Ty::Borrow(..) => how.extend([Retype::Mut, Retype::Head]),
        Ty::Dyn(..) => how.extend([Retype::Mut, Retype::Region]),
        Ty::Boxed(..) | Ty::RRef(..) | Ty::Gen(..) | Ty::Rc(..) => {
            how.extend([Retype::Region, Retype::Head])
        }
        Ty::Ptr(..) | Ty::Mem(_) => how.push(Retype::Region),
        Ty::Slice(..) | Ty::Array(..) => {}
        Ty::Named(_, h, args) => {
            if h.is_some() {
                how.push(Retype::Region);
            }
            if !args.is_empty() {
                how.push(Retype::Nest);
            }
        }
        Ty::Fn(..) => how.push(Retype::Portable),
        Ty::Unit
        | Ty::Int
        | Ty::Bool
        | Ty::Char
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..)
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Param(_)
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..) => {}
    }
    // Scalars carry little to break: mostly leave them to another operator.
    if how.len() == 1 && rng.chance(75) {
        return None;
    }
    if how.len() == 1 || rng.chance(25) {
        how.push(Retype::Wrap);
    }
    let pick = how[rng.below(how.len())];
    match pick {
        Retype::Replace => {
            let r = rng.pick(&pool.tys)?;
            if r == t {
                return None;
            }
            *t = r.clone();
        }
        Retype::List => {
            let Ty::Owner(_, _, l) = t else { return None };
            if !l.is_empty() && rng.chance(50) {
                l.remove(rng.below(l.len()));
            } else {
                let r = rng.pick(&pool.tys)?.clone();
                let at = rng.below(l.len() + 1);
                l.insert(at, r);
            }
        }
        Retype::Mut => {
            let (Ty::Borrow(m, _, _) | Ty::Dyn(_, m, _, _)) = t else {
                return None;
            };
            *m = flipped(*m);
        }
        Retype::Region => {
            let r = rng.pick(&pool.regions)?.clone();
            match t {
                Ty::Boxed(x, _)
                | Ty::RRef(x, _)
                | Ty::Gen(x, _)
                | Ty::Rc(_, x, _)
                | Ty::Ptr(x, _)
                | Ty::Mem(x)
                | Ty::Dyn(x, _, _, _) => {
                    if *x == r {
                        return None;
                    }
                    *x = r;
                }
                Ty::Named(_, Some(x), _) => {
                    if *x == r {
                        return None;
                    }
                    *x = r.into();
                }
                _ => return None,
            }
        }
        Retype::Head => {
            let (region, inner) =
                if let Ty::Boxed(r, b) | Ty::RRef(r, b) | Ty::Gen(r, b) | Ty::Rc(_, r, b) = t {
                    (r.clone(), (**b).clone())
                } else if let Ty::Borrow(_, b, _) = t {
                    ("_".to_string(), (**b).clone())
                } else {
                    return None;
                };
            let b = Box::new(inner);
            let opts = [
                Ty::Boxed(region.clone(), b.clone()),
                Ty::RRef(region.clone(), b.clone()),
                Ty::Gen(region.clone(), b.clone()),
                Ty::Borrow(Mutability::Shared, b.clone(), None),
                Ty::Borrow(Mutability::Mut, b.clone(), None),
                Ty::Rc(Count::Plain, region.clone(), b.clone()),
                Ty::Rc(Count::Atomic, region, b),
            ];
            let n = opts[rng.below(opts.len())].clone();
            if n == *t {
                return None;
            }
            *t = n;
        }
        Retype::Nest => {
            let whole = t.clone();
            let Ty::Named(_, _, args) = t else {
                return None;
            };
            let i = rng.below(args.len());
            args[i] = whole;
        }
        Retype::Portable => {
            let Ty::Fn(f) = t else {
                return None;
            };
            f.portable = !f.portable;
        }
        Retype::Wrap => {
            let inner = t.clone();
            *t = match rng.below(4) {
                0 => Ty::Named("Option".into(), None, vec![inner]),
                1 => Ty::Rc(Count::Plain, "_".into(), Box::new(inner)),
                2 => Ty::Rc(Count::Atomic, "_".into(), Box::new(inner)),
                _ => Ty::Borrow(Mutability::of(rng.chance(50)), Box::new(inner), None),
            };
        }
    }
    Some(pick)
}

fn targ_swap(p: &mut Program, m: &mut Mut<'_>) -> bool {
    let is_arg = |pos: Pos| matches!(pos, Pos::Targ | Pos::EffectArg);
    let mut args = Vec::new();
    each_ty(p, &mut |t, pos| {
        if is_arg(pos) {
            args.push(t.clone());
        }
    });
    if args.len() < 2 {
        return false;
    }
    let a = m.rng.below(args.len());
    let mut b = m.rng.below(args.len() - 1);
    if b >= a {
        b += 1;
    }
    if args[a] == args[b] {
        return false;
    }
    let mut i = 0;
    each_ty(p, &mut |t, pos| {
        if is_arg(pos) {
            if i == a {
                *t = args[b].clone();
            } else if i == b {
                *t = args[a].clone();
            }
            i += 1;
        }
    });
    true
}

/// Renames a user item or variant to another name of its namespace (prelude included), with
/// every reference in the user file.
fn item_rename(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let own: Vec<(Ns, String)> = (user_items(p).iter())
        .filter(|it| !it.is_main())
        .flat_map(|it| it.names().into_iter().map(|(ns, n)| (ns, n.to_string())))
        .collect();
    let Some((ns, old)) = m.rng.pick(&own).cloned() else {
        return false;
    };
    let cands: Vec<&String> = (cx.items.get(&ns).into_iter().flatten())
        .filter(|n| **n != old)
        .collect();
    let Some(new) = m.rng.pick(&cands).map(|s| (*s).clone()) else {
        return false;
    };
    let map = BTreeMap::from([(old, new)]);
    let mut f = rename_map(&map);
    for mut it in user_items(p) {
        idents_item(&mut it, &mut f);
    }
    true
}

/// Renames a binder and its uses to a name already in scope or declared: a `let` (over the
/// rest of its block), or any parameter, type or region parameter, capability or closure
/// binder of an item (over the item). How: the binder's kind.
fn binder_rename(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> Option<&'static str> {
    if m.rng.chance(50) {
        let ok = at_site(
            p,
            cx,
            &mut m.rng,
            &mut |v, _| matches!(v, ChildMut::Block(b) if b.stmts.iter().any(|s| matches!(s, Stmt::Let { .. }))),
            &mut |v, env, rng| {
                let ChildMut::Block(b) = v else { return false };
                let lets: Vec<usize> = (0..b.stmts.len())
                    .filter(|&i| matches!(b.stmts[i], Stmt::Let { .. }))
                    .collect();
                let i = lets[rng.below(lets.len())];
                let Stmt::Let { name, .. } = &b.stmts[i] else {
                    return false;
                };
                let old = name.clone();
                let mut scope = env.to_vec();
                extend_lets(&mut scope, b, i, cx);
                let mut cands: Vec<String> = values(&scope);
                cands.retain(|c| *c != old);
                if cands.is_empty() || rng.chance(20) {
                    cands.extend(cx.item_names().cloned());
                }
                let Some(new) = rng.pick(&cands).cloned() else {
                    return false;
                };
                let map = BTreeMap::from([(old, new)]);
                let mut f = rename_map(&map);
                if let Stmt::Let { name, .. } = &mut b.stmts[i] {
                    f(name);
                }
                for j in i + 1..units(b) {
                    idents_expr(unit_mut(b, j), &mut f);
                }
                true
            },
        );
        return ok.then_some("let");
    }
    // Item-level binders.
    let mut its = user_items(p);
    if its.is_empty() {
        return None;
    }
    let k = m.rng.below(its.len());
    let it = &mut its[k];
    let mut binders: Vec<(String, &'static str)> = Vec::new();
    if let Some(tps) = it.tparams() {
        binders.extend(tps.iter().map(|t| {
            let what = if t.bound.sort == ParamSort::Region {
                "region-param"
            } else {
                "type-param"
            };
            (t.name.clone(), what)
        }));
    }
    match it {
        ItemMut::Fn(f) => {
            binders.extend(f.params.iter().map(|p| (p.name.clone(), "param")));
            binders.extend(f.caps.iter().map(|c| (c.name.clone(), "cap")));
        }
        ItemMut::Handler(h) => {
            binders.extend(h.caps.iter().map(|c| (c.name.clone(), "cap")));
            for c in &h.clauses {
                binders.extend(c.params.iter().map(|p| (p.name.clone(), "clause-param")));
            }
        }
        ItemMut::Extern(x) => binders.extend(x.params.iter().map(|p| (p.name.clone(), "param"))),
        ItemMut::Struct(s) => {
            if let Some(d) = &s.drop {
                binders.extend(d.caps.iter().map(|c| (c.name.clone(), "cap")));
            }
        }
        ItemMut::Enum(_) | ItemMut::Effect(_) | ItemMut::Const(_) | ItemMut::Alias(_) => {}
    }
    // Closure binders inside the item.
    walk_items(std::slice::from_mut(it), cx, &mut |v, _| {
        if let ChildMut::Expr(e) = v
            && let ExprKind::Closure {
                rparams, params, ..
            } = &e.kind
        {
            binders.extend(rparams.iter().map(|r| (r.clone(), "closure-region")));
            binders.extend(params.iter().map(|p| (p.name.clone(), "closure-param")));
        }
        false
    });
    let (old, what) = m.rng.pick(&binders)?.clone();
    let cands: Vec<String> = if m.rng.chance(30) {
        cx.item_names().filter(|n| **n != old).cloned().collect()
    } else {
        let mut names = BTreeSet::new();
        idents_item(it, &mut |s| {
            names.insert(s.clone());
        });
        names.into_iter().filter(|n| *n != old).collect()
    };
    let new = m.rng.pick(&cands)?.clone();
    let map = BTreeMap::from([(old, new)]);
    idents_item(it, &mut rename_map(&map));
    Some(what)
}

// ---------------------------------------------------------------- splicing

/// Copies `donor`'s items `roots` and those they name, transitively, into `p`, renaming those
/// whose names `p`'s facts `cx` already declare; returns the renames, for code that names them.
fn splice_deps(
    p: &mut Program,
    cx: &Cx,
    donor: &Parsed,
    roots: impl IntoIterator<Item = usize>,
    m: &mut Mut<'_>,
) -> BTreeMap<String, String> {
    let mut picked = BTreeSet::new();
    let mut chosen: Vec<Item> = Vec::new();
    let mut work: Vec<usize> = roots.into_iter().collect();
    while let Some(i) = work.pop() {
        if !picked.insert(i) {
            continue;
        }
        let mut it = donor.items[i].clone();
        idents_item(&mut it.as_mut(), &mut |s| {
            work.extend(donor.declares.get(s.as_str()))
        });
        chosen.push(it);
    }
    let taken: BTreeSet<&str> = cx.item_names().map(String::as_str).collect();
    let mut map = BTreeMap::new();
    for it in &mut chosen {
        for (_, n) in it.as_mut().names() {
            if taken.contains(n) {
                map.insert(n.to_string(), m.fresh(&format!("{n}M")));
            }
        }
    }
    let first = first_new_item(p);
    for (item, mut it) in (first..).zip(chosen) {
        let mut view = it.as_mut();
        idents_item(&mut view, &mut rename_map(&map));
        *view.span_mut() = new_item_span(item);
        it.push_into(p);
    }
    map
}

/// The item number of the first item added to `p`: added items print after the user file's
/// own, as the printer orders items by `span.item`.
fn first_new_item(p: &mut Program) -> u32 {
    (user_items(p).iter().map(|it| it.span().item.0).max()).unwrap_or(0) + 1
}

/// The span of the added user item numbered `item`.
fn new_item_span(item: u32) -> Span {
    Span {
        file: FileId::USER,
        item: ItemId(item),
        lo: 0,
        hi: 0,
    }
}

fn splice_item(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let donor = m.donor();
    let roots: Vec<usize> = (0..donor.items.len())
        .filter(|&i| !matches!(&donor.items[i], Item::Fn(f) if f.name == "main"))
        .collect();
    let Some(&root) = m.rng.pick(&roots) else {
        return false;
    };
    splice_deps(p, cx, donor, [root], m);
    true
}

/// Copies a statement of a donor seed (with the items it needs) into a block, its free names
/// mapped to names in scope there.
fn splice_stmt(p: &mut Program, cx: &Cx, m: &mut Mut<'_>) -> bool {
    let donor = m.donor();
    let dcx = Cx::new(&donor.prog);
    let mut pool = donor.items.clone();
    let mut items: Vec<ItemMut<'_>> = pool.iter_mut().map(Item::as_mut).collect();
    let mut n = 0;
    walk_items(&mut items, &dcx, &mut |v, _| {
        if let ChildMut::Block(b) = v {
            n += b.stmts.len();
        }
        false
    });
    if n == 0 {
        return false;
    }
    let mut k = m.rng.below(n);
    let mut picked: Option<(Stmt, Vec<Bind>)> = None;
    walk_items(&mut items, &dcx, &mut |v, env| {
        if let ChildMut::Block(b) = v {
            if k < b.stmts.len() {
                let mut env = env.to_vec();
                extend_lets(&mut env, b, k, &dcx);
                picked = Some((b.stmts[k].clone(), env));
                return true;
            }
            k -= b.stmts.len();
        }
        false
    });
    let Some((mut s, denv)) = picked else {
        return false;
    };
    let mut used = BTreeSet::new();
    idents_expr(stmt_expr_mut(&mut s), &mut |n| {
        used.insert(n.clone());
    });
    let roots: Vec<usize> = (used.iter())
        .filter_map(|n| donor.declares.get(n).copied())
        .collect();
    let renames = splice_deps(p, cx, donor, roots, m);
    let free: Vec<Bind> = (denv.into_iter())
        .filter(|b| used.contains(&b.name))
        .collect();
    let cx2 = Cx::new(p);
    at_site(
        p,
        &cx2,
        &mut m.rng,
        &mut |v, _| matches!(v, ChildMut::Block(_)),
        &mut |v, env, rng| {
            let ChildMut::Block(b) = v else { return false };
            let at = rng.below(b.stmts.len() + 1);
            let mut env = env.to_vec();
            extend_lets(&mut env, b, at, &cx2);
            let mut map = renames.clone();
            for f in &free {
                let cands: Vec<&Bind> = env.iter().filter(|b| b.is_cap() == f.is_cap()).collect();
                if let Some(t) = rng.pick(&cands) {
                    map.insert(f.name.clone(), t.name.clone());
                }
            }
            let mut s = s.clone();
            idents_expr(stmt_expr_mut(&mut s), &mut rename_map(&map));
            b.stmts.insert(at, s);
            true
        },
    )
}

// ---------------------------------------------------------------- minimisation

/// Delta debugging: greedily applies reductions while `fails` holds of the printed result,
/// judging at most `budget` candidates until `deadline`. Returns the smallest failing text
/// (`src` itself when no reduction keeps it failing) and the number of candidates judged.
pub fn minimise(
    src: &str,
    budget: usize,
    deadline: std::time::Instant,
    fails: &mut dyn FnMut(&str) -> bool,
) -> (String, usize) {
    let Ok(mut cur) = weir::Analysis::new("min.w", src).into_program() else {
        return (src.to_string(), 0);
    };
    let mut text = src.to_string();
    let mut len = weir::print::program(&cur).len();
    let mut judged = 0;
    'round: loop {
        for r in reductions(&mut cur) {
            if judged >= budget || std::time::Instant::now() >= deadline {
                break 'round;
            }
            let cand = reduce(&cur, r);
            let t = weir::print::program(&cand);
            if t.len() >= len {
                continue;
            }
            judged += 1;
            if fails(&t) {
                cur = cand;
                len = t.len();
                text = t;
                continue 'round;
            }
        }
        break;
    }
    (text, judged)
}

/// One candidate reduction for delta debugging; `reduce` applies it to a copy.
#[derive(Clone, Copy, Debug)]
enum Shrink {
    /// Drop the `k`th user item that is not `main`.
    Item(usize),
    /// Drop the `k`th handler clause or `finally`.
    Clause(usize),
    /// Drop the `k`th statement (`common::walk` order).
    Stmt(usize),
    /// Drop `main`'s `k`th capability parameter.
    MainCap(usize),
    /// Make the `k`th `let` whose initialiser is not `0` bind `0`.
    LetZero(usize),
    /// The `k`th expression simplification (`common::walk` order): an `if` branch, a wrapper's
    /// body, an operand, a smaller literal, a decided `coin()`.
    Simplify(usize),
}

/// The candidate reductions of `p` for delta debugging, largest first; `p` is mutable for
/// `user_items` alone.
fn reductions(p: &mut Program) -> Vec<Shrink> {
    let items = user_items(p).iter().filter(|it| !it.is_main()).count();
    let mut out: Vec<Shrink> = (0..items).map(Shrink::Item).collect();
    let n_clauses: usize = (p.handlers.iter().filter(|h| user(h.span)))
        .map(|h| h.clauses.len() + usize::from(h.finally.is_some()))
        .sum();
    out.extend((0..n_clauses).map(Shrink::Clause));
    let mut sizes = Vec::new();
    let (mut lets, mut simpl) = (0, 0);
    for n in walk::nodes(walk::user_bodies(p).map(Child::Block)) {
        match n {
            Child::Block(b) => {
                for s in &b.stmts {
                    lets += usize::from(zeroable(s));
                    sizes.push(walk::nodes([Child::Expr(stmt_expr(s))]).count());
                }
            }
            Child::Expr(e) => simpl += simpler(e).count(),
        }
    }
    let mut stmts: Vec<usize> = (0..sizes.len()).collect();
    stmts.sort_by_key(|&i| (std::cmp::Reverse(sizes[i]), i));
    out.extend(stmts.into_iter().map(Shrink::Stmt));
    let caps = main_fn(p).map_or(0, |f| f.caps.len());
    out.extend((0..caps).map(Shrink::MainCap));
    out.extend((0..lets).map(Shrink::LetZero));
    out.extend((0..simpl).map(Shrink::Simplify));
    out
}

/// A copy of `p` with `r` applied.
fn reduce(p: &Program, r: Shrink) -> Program {
    let mut q = p.clone();
    let (mut i, mut done) = (0, false);
    match r {
        Shrink::Item(k) => {
            let span = (user_items(&mut q).into_iter())
                .filter(|it| !it.is_main())
                .nth(k)
                .map(|it| it.span());
            if let Some(s) = span {
                remove_item(&mut q, s);
            }
        }
        Shrink::Clause(k) => {
            for h in q.handlers.iter_mut().filter(|h| user(h.span)) {
                if k < i + h.clauses.len() {
                    h.clauses.remove(k - i);
                    break;
                }
                i += h.clauses.len();
                if h.finally.is_some() {
                    if k == i {
                        h.finally = None;
                        break;
                    }
                    i += 1;
                }
            }
        }
        Shrink::Stmt(k) => each_node_mut(&mut q, &mut |n| {
            if let ChildMut::Block(b) = n
                && !done
            {
                if k < i + b.stmts.len() {
                    b.stmts.remove(k - i);
                    done = true;
                }
                i += b.stmts.len();
            }
        }),
        Shrink::MainCap(k) => {
            if let Some(f) = main_fn_mut(&mut q) {
                f.caps.remove(k);
            }
        }
        Shrink::LetZero(k) => each_node_mut(&mut q, &mut |n| {
            if let ChildMut::Block(b) = n {
                for s in b.stmts.iter_mut().filter(|s| zeroable(s)) {
                    if i == k {
                        *stmt_expr_mut(s) = ex(ExprKind::Int(0));
                    }
                    i += 1;
                }
            }
        }),
        Shrink::Simplify(k) => each_node_mut(&mut q, &mut |n| {
            if let ChildMut::Expr(e) = n
                && !done
            {
                let s = simpler(e);
                let c = s.count();
                if k < i + c {
                    let new = s.nth(k - i);
                    *e = new;
                    done = true;
                }
                i += c;
            }
        }),
    }
    q
}

/// A `let` whose initialiser can become `0`.
fn zeroable(s: &Stmt) -> bool {
    matches!(s, Stmt::Let { init, .. } if !matches!(init.kind, ExprKind::Int(0)))
}

/// The simpler forms of one expression (`Shrink::Simplify`).
enum Simpler<'a> {
    None,
    /// An `if`'s branches.
    Branches(&'a Block, &'a Block),
    /// The expression an `on_abort` guards, or a block's lone tail.
    Inner(&'a Expr),
    /// A `with`'s, `shield`'s or activation's body.
    Body(&'a Block),
    Operands(&'a Expr, &'a Expr),
    /// A literal other than `0`: `0`, and `1` unless it is `1`.
    Int(i64),
    /// `coin()`: `false` and `true`.
    Coin,
}

fn simpler(e: &Expr) -> Simpler<'_> {
    use ExprKind as K;
    match &e.kind {
        K::If(_, t, f) => Simpler::Branches(t, f),
        K::OnAbort(x, _) => Simpler::Inner(x),
        K::With { body, .. }
        | K::WithCanon { body, .. }
        | K::Shield(body)
        | K::Within(_, body)
        | K::Activate { body, .. } => Simpler::Body(body),
        K::Block(b) => match (&b.tail, b.stmts.is_empty()) {
            (Some(t), true) => Simpler::Inner(t),
            (Some(_), false) | (None, _) => Simpler::None,
        },
        K::Binary(_, a, b) => Simpler::Operands(a, b),
        K::Int(0) => Simpler::None,
        K::Int(n) => Simpler::Int(*n),
        K::Call { callee, .. } if is_coin(callee) => Simpler::Coin,
        K::Call { .. }
        | K::Unit
        | K::IntLit(..)
        | K::FloatLit(..)
        | K::Bool(_)
        | K::Char(_)
        | K::Str(_)
        | K::ByteStr(_)
        | K::Var(_)
        | K::StructLit(..)
        | K::New { .. }
        | K::Dyn { .. }
        | K::Field(..)
        | K::ArrayLit(_)
        | K::Borrow(..)
        | K::Deref(..)
        | K::Assign(..)
        | K::Perform { .. }
        | K::Discard(_)
        | K::Forget(_)
        | K::Destroy { .. }
        | K::Event(_)
        | K::Loop(..)
        | K::For { .. }
        | K::Unsafe(_)
        | K::Closure { .. }
        | K::Resume(..)
        | K::Cancel(_)
        | K::Abort(_)
        | K::Par { .. }
        | K::Match { .. }
        | K::Return(_)
        | K::Break(..)
        | K::Continue(_)
        | K::Hole(..)
        | K::Uninit
        | K::FieldLoop { .. }
        | K::ReflectField(..)
        | K::Reflect(_)
        | K::VariantMatch { .. }
        | K::ReflectLit { .. }
        | K::ReflectMatch { .. }
        | K::Const(..) => Simpler::None,
    }
}

impl Simpler<'_> {
    fn count(&self) -> usize {
        match self {
            Simpler::None => 0,
            Simpler::Inner(_) | Simpler::Body(_) => 1,
            Simpler::Branches(..) | Simpler::Operands(..) | Simpler::Coin => 2,
            Simpler::Int(n) => 1 + usize::from(*n != 1),
        }
    }

    /// The `k`th simpler form, `k < count()`.
    fn nth(&self, k: usize) -> Expr {
        match (self, k) {
            (Simpler::Branches(t, _), 0) => ex(ExprKind::Block((*t).clone())),
            (Simpler::Branches(_, f), _) => ex(ExprKind::Block((*f).clone())),
            (Simpler::Inner(x), _) => (*x).clone(),
            (Simpler::Body(b), _) => ex(ExprKind::Block((*b).clone())),
            (Simpler::Operands(a, _), 0) => (*a).clone(),
            (Simpler::Operands(_, b), _) => (*b).clone(),
            (Simpler::Int(_), 0) => ex(ExprKind::Int(0)),
            (Simpler::Int(_), _) => ex(ExprKind::Int(1)),
            (Simpler::Coin, k) => ex(ExprKind::Bool(k == 1)),
            (Simpler::None, _) => unreachable!("no simpler form"),
        }
    }
}

/// The other borrow mode.
fn flipped(m: Mutability) -> Mutability {
    match m {
        Mutability::Shared => Mutability::Mut,
        Mutability::Mut => Mutability::Shared,
    }
}
