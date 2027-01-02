//! By-value closures (surface.md §5, decision 4078): a closure literal written where a type
//! parameter bounded by a closure trait (`std::fun`'s `Fn0`–`Fn3`) is expected is a struct of
//! its captures, a canonical impl of the trait for it, and the struct literal. Lowering the
//! literal (`expr::construct`) lowers its body in the enclosing body, its captured locals named
//! by placeholders; this module reads the body's uses of them, which decide each capture's form,
//! and turns the settled body into the impl's clause.

use std::collections::{HashMap, HashSet};

use super::Output;
use super::env::Env;
use super::unused::Bits;
use crate::prelude::{CT, HEAP};
use crate::syntax::{
    AMBIENT, Block, BlockId, CALLER, CLOSURE_STRUCT, CanonDecl, CapParam, ChildMut, Clause, Destr,
    Expr, ExprId, ExprKind, FOREIGN_REGION, HOME, HandlerAttrs, HandlerDecl, ItemId, ItemNodes,
    Kind, LoopDomain, MatchMode, Mutability, Param, ParamSort, Program, ReflectQuery, SELF_PARAM,
    Span, Stmt, StructDecl, Ty, TypeBoundDecl, TypeParam,
};

/// The Core W names of the closure traits, by arity: `std::fun`'s `Fn0`–`Fn3`.
pub const FN_TRAITS: [&str; 4] = [
    "Fn0__std__fun",
    "Fn1__std__fun",
    "Fn2__std__fun",
    "Fn3__std__fun",
];

/// The Core W name of the closure trait `Fn0`–`Fn3` a bound written `name` (or `Fn(…)`) names.
pub fn fn_core(name: &str) -> Option<&'static str> {
    (FN_TRAITS.iter())
        .find(|c| c.strip_prefix(name) == Some("__std__fun"))
        .copied()
}

/// The row of each closure-trait literal of `prog` as lowering settled it (surface.md §10,
/// decision 67), never written: per impl the literal lowered to, its span and its capabilities.
/// A literal in a row-generic item has an impl per row instance besides, at the same span.
pub fn literal_rows(prog: &Program) -> impl Iterator<Item = (Span, &[CapParam])> {
    let literal = |name: &str| {
        FN_TRAITS.iter().any(|t| {
            (name.strip_prefix(t))
                .and_then(|rest| rest.strip_prefix("__"))
                .is_some_and(|rest| rest.starts_with(CLOSURE_STRUCT))
        })
    };
    (prog.handlers.iter())
        .filter(move |h| literal(&h.name))
        .map(|h| (h.span, h.caps.as_slice()))
}

/// What a captured local is named by in a closure-trait literal's body while it is lowered,
/// before its own Core W name.
pub const PLACEHOLDER: &str = "__cap_";

/// The note an error a closure-trait literal's body causes ends with.
pub const NOTE: &str = "a stored closure is supplied its row per call, by effect, where it is pulled: it names no capability, its `Alloc` or `Free` serves the region its puller's serves, and its row holds no effect that lends";

/// How a captured local is held by the closure's struct (decision 4078): a `copy` local the
/// body only reads is copied, any other local only read is borrowed `&`, a written one `&mut`;
/// what an `&mut` local points to is lent `&` where the body only reads through it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Copy,
    Lent,
    Shared,
    Mut,
}

/// What a captured local's type is to a closure body that uses a value of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Taken {
    /// `copy`: read.
    Copied,
    /// An `&mut`: lent on, `&mut *x`, as at a call outside a closure.
    Reborrowed,
    /// Any other: moved.
    Moved,
}

/// What a closure body does with one captured local.
#[derive(Clone, Debug, Default)]
pub struct Use {
    pub written: bool,
    /// Named other than as the base of a field or a dereference.
    pub whole: bool,
    /// The first by-value use of a non-`copy` place under it.
    pub moved: Option<Span>,
}

/// A closure body's uses of its captures, by placeholder, in first-use order.
#[derive(Default)]
pub struct Uses {
    pub order: Vec<String>,
    pub of: HashMap<String, Use>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    Value,
    Read,
    Write,
}

/// The uses in `body` of the locals `captured` names; `taken` says what a by-value use of an
/// expression does to the place it is.
pub fn uses(
    body: crate::syntax::Child<'_>,
    captured: &dyn Fn(&str) -> bool,
    taken: &dyn Fn(ExprId) -> Taken,
) -> Uses {
    let mut w = UseWalk {
        captured,
        taken,
        out: Uses::default(),
    };
    match body {
        crate::syntax::Child::Expr(e) => w.expr(e, At::Value),
        crate::syntax::Child::Block(b) => w.block(b),
    }
    w.out
}

struct UseWalk<'a> {
    captured: &'a dyn Fn(&str) -> bool,
    taken: &'a dyn Fn(ExprId) -> Taken,
    out: Uses,
}

impl UseWalk<'_> {
    fn block(&mut self, b: &Block) {
        crate::syntax::Child::Block(b).children(|c| match c {
            crate::syntax::Child::Expr(e) => self.expr(e, At::Value),
            crate::syntax::Child::Block(b) => self.block(b),
        });
    }

    fn entry(&mut self, x: &str) -> &mut Use {
        if !self.out.of.contains_key(x) {
            self.out.order.push(x.to_string());
        }
        self.out.of.entry(x.to_string()).or_default()
    }

    /// The local a place expression is rooted at, through fields and dereferences.
    fn root(e: &Expr) -> Option<&str> {
        match &e.kind {
            ExprKind::Var(x) => Some(x),
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
                Self::root(b)
            }
            _ => None,
        }
    }

    fn place(m: Mutability) -> At {
        if m.is_mut() { At::Write } else { At::Read }
    }

    fn expr(&mut self, e: &Expr, at: At) {
        let (at, moves) = match (at, &e.kind) {
            (
                At::Value,
                ExprKind::Var(_)
                | ExprKind::Field(..)
                | ExprKind::ReflectField(..)
                | ExprKind::Deref(..),
            ) => match (self.taken)(e.id) {
                Taken::Copied => (at, false),
                Taken::Reborrowed => (At::Write, false),
                Taken::Moved => (at, true),
            },
            _ => (at, false),
        };
        match &e.kind {
            ExprKind::Var(x) if (self.captured)(x) => {
                let span = e.span;
                let u = self.entry(x);
                u.written |= at == At::Write;
                u.whole = true;
                if moves {
                    u.moved.get_or_insert(span);
                }
            }
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
                if moves
                    && let Some(x) = Self::root(b)
                    && (self.captured)(x)
                {
                    let span = e.span;
                    self.entry(x).moved.get_or_insert(span);
                }
                let base = if at == At::Value { At::Read } else { at };
                match &b.kind {
                    ExprKind::Var(x) if (self.captured)(x) => {
                        self.entry(x).written |= base == At::Write;
                    }
                    _ => self.expr(b, base),
                }
            }
            ExprKind::Borrow(m, b) => self.expr(b, Self::place(*m)),
            ExprKind::Assign(l, r) => {
                self.expr(l, At::Write);
                self.expr(r, At::Value);
            }
            ExprKind::Match {
                mode: MatchMode::Borrow(m),
                scrutinee,
                arms,
            } => {
                self.expr(scrutinee, Self::place(*m));
                for a in arms {
                    self.expr(&a.body, At::Value);
                }
            }
            ExprKind::VariantMatch {
                mutability,
                scrutinee,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee, Self::place(*mutability));
                self.expr(then, At::Value);
                self.expr(otherwise, At::Value);
            }
            ExprKind::ReflectMatch {
                mutability,
                scrutinee,
                arm,
                ..
            } => {
                self.expr(scrutinee, Self::place(*mutability));
                self.expr(arm, At::Value);
            }
            ExprKind::Destroy { var: x, .. } | ExprKind::Forget(x) | ExprKind::Discard(x)
                if (self.captured)(x) =>
            {
                let span = e.span;
                self.entry(x).moved.get_or_insert(span);
            }
            _ => self.children(e),
        }
    }

    fn children(&mut self, e: &Expr) {
        crate::syntax::Child::Expr(e).children(|c| match c {
            crate::syntax::Child::Expr(x) => self.expr(x, At::Value),
            crate::syntax::Child::Block(b) => self.block(b),
        });
    }
}

/// One captured local: the struct's field, the placeholder the body names it by, how it is
/// held, and the local's type, the closure's home region written `home` (`Closure::home`).
pub struct Capture {
    pub field: String,
    pub placeholder: String,
    pub mode: Mode,
    pub ty: Ty,
}

impl Capture {
    /// The field's type: the local's, or a borrow of it.
    fn field_ty(&self) -> Ty {
        match self.mode {
            Mode::Copy => self.ty.clone(),
            Mode::Lent => match &self.ty {
                Ty::Borrow(_, t, _) => Ty::Borrow(Mutability::Shared, t.clone(), None),
                t => t.clone(),
            },
            Mode::Shared => Ty::Borrow(Mutability::Shared, Box::new(self.ty.clone()), None),
            Mode::Mut => Ty::Borrow(Mutability::Mut, Box::new(self.ty.clone()), None),
        }
    }
}

/// The type parameter of a closure's struct by which its type names a region its fields do not
/// (`Closure::shows`); no surface name holds `__`.
const SHOWN: &str = "R__";

/// The region parameter that stands, in a closure's handler, for the enclosing item's `_` where
/// the handler's own `_` is another region, and what a message calls it.
const OUTER: (&str, &str) = ("caller__", CALLER);

/// Whether `r` is a region every item names alike, which no lifted one takes as a parameter.
pub fn is_fixed_region(r: &str) -> bool {
    [HEAP, CT, FOREIGN_REGION].contains(&r)
}

/// The regions a closure literal may name that the item it is lifted to does not bind.
#[derive(Clone, Debug, Default)]
pub struct Outside {
    /// Those other than `_` in scope where the literal is written: the enclosing item's region
    /// parameters, its locals that own or borrow an owner, what its capabilities serve.
    pub binders: Vec<String>,
    /// The region the capabilities of the closure's row serve, which the handler names `_`
    /// (R-Canon clause 8); `None` when its row has none that serves a region.
    pub served: Option<String>,
}

/// How a lifted item names the enclosing item's regions: what its row's capabilities serve is
/// `_`, any other a region parameter of the handler, under its own name.
struct Regions<'a> {
    served: Option<&'a str>,
    /// The parameters, by the region each is for, sorted; `None` where `_` is the one region
    /// around the literal, so that its item is written as it stands.
    params: Option<Vec<(String, String)>>,
}

impl Regions<'_> {
    /// Region `r` of the enclosing item, as the handler names it.
    fn name(&self, r: &str) -> String {
        let mut params = self.params.iter().flatten();
        if self.params.is_some() && self.served == Some(r) {
            return AMBIENT.to_string();
        }
        let param = params.find(|(of, _)| of == r);
        param.map_or(r, |(_, name)| name).to_string()
    }

    /// `t` as the handler writes it.
    fn ty(&self, t: &Ty) -> Ty {
        if self.params.is_none() {
            return t.clone();
        }
        t.map_regions(&|r| self.name(r))
    }

    /// `t` as the `canon` declaration writes it, which declares no region: each is `_`, bound
    /// where the installation resolves.
    fn aside(&self, t: &Ty) -> Ty {
        if self.params.is_none() {
            return t.clone();
        }
        t.map_regions(&|r| if is_fixed_region(r) { r } else { AMBIENT }.to_string())
    }

    /// The handler's region parameters, declared at `span`.
    fn tparams(&self, span: Span) -> impl Iterator<Item = TypeParam> {
        (self.params.iter().flatten()).map(move |(_, name)| TypeParam {
            name: name.clone(),
            bound: TypeBoundDecl {
                sort: ParamSort::Region,
                span: Some(span),
                ..TypeBoundDecl::default()
            },
            default: None,
            span,
        })
    }
}

/// `tps`, the types their bounds write mapped by `f`.
fn bounds_at(tps: &[TypeParam], f: &dyn Fn(&Ty) -> Ty) -> Vec<TypeParam> {
    let mut tps = tps.to_vec();
    for (t, _) in (tps.iter_mut())
        .flat_map(|tp| &mut tp.bound.canon)
        .flat_map(|c| &mut c.args)
    {
        *t = f(t);
    }
    tps
}

/// Passes each type `e` writes to `f`, its operands' excepted.
fn written_tys(e: &mut Expr, f: &mut dyn FnMut(&mut Ty)) {
    match &mut e.kind {
        ExprKind::StructLit(_, targs, _)
        | ExprKind::New { targs, .. }
        | ExprKind::Call { targs, .. }
        | ExprKind::With { targs, .. }
        | ExprKind::WithCanon { targs, .. } => targs.iter_mut().for_each(|(t, _)| f(t)),
        ExprKind::Closure {
            caps, params, ret, ..
        } => {
            for (t, _) in caps.iter_mut().flat_map(|c| &mut c.effect_args) {
                f(t);
            }
            params.iter_mut().for_each(|p| f(&mut p.ty));
            f(ret);
        }
        ExprKind::Hole(_, Some((t, _)))
        | ExprKind::Reflect(ReflectQuery::TypeName(t, _))
        | ExprKind::FieldLoop {
            domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
            ..
        }
        | ExprKind::ReflectLit {
            domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
            ..
        } => f(t),
        _ => {}
    }
}

/// A closure literal's settled parts, its body lowered in the enclosing item and finalized.
pub struct Closure {
    /// The struct's name, `Clo__N`.
    pub name: String,
    /// The region the captured values live in, which the fields name `home` (R-Home), so the
    /// struct is homed there; `None` when the captures name no region but `heap`.
    pub home: Option<String>,
    /// The region the closure's struct names in a type argument, one its result's type names
    /// and no field does, so that its type determines the trait's arguments with their regions
    /// (R-Canon clause 5).
    pub shows: Option<String>,
    pub outside: Outside,
    /// The closure trait's Core W name.
    pub trait_core: String,
    pub tparams: Vec<TypeParam>,
    pub captures: Vec<Capture>,
    /// The clause's parameters after `__self`.
    pub params: Vec<Param>,
    /// The trait's arguments after `Self`.
    pub args: Vec<Ty>,
    pub body: Block,
    pub span: Span,
    /// The clause's capabilities: its associated row's and its own stand-in's (`rows`).
    pub caps: Vec<CapParam>,
}

impl Closure {
    /// The region parameters its handler takes, by the region each stands for, sorted: each
    /// region that the captures, the trait's arguments or the body, of types `tys`, name, but
    /// the served one, which is its `_`. `None` where no region but `_` is around the literal.
    fn region_params(&self, tys: &[Ty]) -> Option<Vec<(String, String)>> {
        let outside = &self.outside;
        // `home` in a capture's type is the closure's, whose region `self.home` names.
        let mut named = Vec::new();
        (self.captures.iter()).for_each(|c| c.ty.regions(&mut named));
        named.retain(|r| r != HOME);
        named.extend(self.home.clone());
        self.args.iter().for_each(|t| t.regions(&mut named));
        let served = outside.served.as_ref().is_some_and(|r| r != AMBIENT);
        let other = |r: &String| r != AMBIENT && !is_fixed_region(r);
        if !served && !outside.binders.iter().chain(&named).any(other) {
            return None;
        }
        // The body's own owners are its own.
        let mut body = Vec::new();
        crate::check::walk_block(&self.body, &mut |e: &Expr| {
            tys[e.id.local as usize].regions(&mut body);
        });
        body.retain(|r| r == AMBIENT || outside.binders.contains(r));
        named.append(&mut body);
        named.sort_unstable();
        named.dedup();
        named.retain(|r| !is_fixed_region(r) && outside.served.as_ref() != Some(r));
        let params = named.into_iter().map(|r| {
            let taken = self.params.iter().any(|p| p.name == r);
            let name = match r.as_str() {
                AMBIENT => OUTER.0.to_string(),
                HOME => format!("{r}__"),
                _ if taken => format!("{r}__"),
                _ => r.clone(),
            };
            (r, name)
        });
        Some(params.collect())
    }

    /// The struct's type, at its own parameters, homed in `home` and showing region `shows`.
    pub fn self_ty(
        name: &str,
        tparams: &[TypeParam],
        home: Option<&str>,
        shows: Option<&str>,
    ) -> Ty {
        let args = TypeParam::types(tparams).map(|tp| Ty::Param(tp.name.clone()));
        let shown = shows.map(|r| Ty::RRef(r.to_string(), Box::new(Ty::Unit)));
        Ty::Named(
            name.into(),
            home.map(Into::into),
            args.chain(shown).collect(),
        )
    }

    /// The struct's declaration: `forget copy` unless a capture is `&mut` (R-Kinds). Its type
    /// parameters are the impl's without their trait bounds, which only the body uses, and the
    /// one it `shows` a region by.
    pub fn struct_decl(
        name: &str,
        tparams: &[TypeParam],
        captures: &[Capture],
        shows: bool,
        span: Span,
    ) -> StructDecl {
        let shown = shows.then(|| TypeParam {
            name: SHOWN.to_string(),
            bound: TypeBoundDecl::default(),
            default: None,
            span,
        });
        let fields = captures.iter().map(|c| Param {
            name: c.field.clone(),
            ty: c.field_ty(),
            held: false,
            keep: false,
            group: None,
            mutable: false,
            out: false,
            span,
            ty_span: span,
        });
        StructDecl {
            exported: false,
            name: name.to_string(),
            shown: None,
            destr: Destr::Forget,
            fix: false,
            affine: false,
            copy: captures.iter().all(|c| c.mode != Mode::Mut),
            align: None,
            unsafe_portable: None,
            invariant: Vec::new(),
            fields: fields.collect(),
            on_abort: None,
            drop: None,
            span,
            tparams: (tparams.iter().cloned())
                .map(|mut tp| {
                    tp.bound.canon.clear();
                    if !tp.bound.writes_type_bounds() {
                        tp.bound.span = None;
                    }
                    tp
                })
                .chain(shown)
                .collect(),
        }
    }
}

/// The impl's type parameters: the enclosing item's that the captures and the trait's arguments
/// name, with their kind bounds and, for one of `called`, whose impls the body calls, the traits
/// with a row it is bounded by (any other trait bound is a capability the body cannot use).
pub fn impl_tparams(
    enclosing: &[TypeParam],
    named: &[String],
    called: &[String],
) -> Vec<TypeParam> {
    (TypeParam::types(enclosing))
        .filter(|tp| named.contains(&tp.name))
        .map(|tp| {
            let b = &tp.bound;
            let mut bound = TypeBoundDecl {
                sort: b.sort,
                destr: b.destr,
                copy: b.copy,
                portable: b.portable,
                fix: b.fix,
                owned: b.owned,
                canon: if called.contains(&tp.name) {
                    b.canon.clone()
                } else {
                    Vec::new()
                },
                ..TypeBoundDecl::default()
            };
            if bound.writes_type_bounds() {
                bound.span = Some(tp.span);
            }
            TypeParam {
                name: tp.name.clone(),
                bound,
                default: None,
                span: tp.span,
            }
        })
        .collect()
}

/// One literal's struct, handler and `canon` declaration, written in item `enclosing`.
pub struct Items {
    pub enclosing: ItemId,
    pub strukt: StructDecl,
    pub handler: HandlerDecl,
    pub canon: CanonDecl,
}

/// Emits `c`, written in item `enclosing` whose expression types and values are `enclosing`'s: its
/// clause body becomes item nodes of its own, each placeholder the capture's place under
/// `__self`; the declarations wait in `out.closures` for their anchoring.
pub fn emit(
    env: &mut Env,
    out: &mut Output,
    enclosing: ItemId,
    (enclosing_tys, enclosing_values): (&[Ty], &Bits),
    mut c: Closure,
) {
    let item = ItemId(out.prog.items.len() as u32);
    out.prog.items.push(ItemNodes::default());
    let regions = Regions {
        params: c.region_params(enclosing_tys),
        served: c.outside.served.as_deref(),
    };
    for (of, name) in regions.params.iter().flatten() {
        if of != name {
            let shown = if of == AMBIENT { OUTER.1 } else { of };
            env.records.local(name.clone(), shown.to_string());
        }
    }
    let name = |r: &Option<String>| r.as_ref().map(|r| regions.name(r));
    let (home, shows) = (name(&c.home), name(&c.shows));
    let self_ty = Closure::self_ty(&c.name, &c.tparams, home.as_deref(), shows.as_deref());
    let mut r = Renumber {
        item,
        old: enclosing_tys,
        old_values: enclosing_values,
        tys: Vec::new(),
        values: Bits::default(),
        blocks: 0,
        captures: &c.captures,
        regions: &regions,
        home: home.as_deref(),
        self_ref: Ty::Borrow(Mutability::Mut, Box::new(self_ty.clone()), None),
        try_exits: &mut out.try_exits,
    };
    r.block(&mut c.body);
    out.prog.items[item.index()] = ItemNodes {
        exprs: r.tys.len() as u32,
        blocks: r.blocks,
    };
    out.types.set_item(
        item,
        std::mem::take(&mut r.tys),
        std::mem::take(&mut r.values),
    );
    env.records.inherit(item, enclosing);

    let strukt = Closure::struct_decl(&c.name, &c.tparams, &c.captures, c.shows.is_some(), c.span);
    env.decls
        .declare_struct(c.name.clone(), std::sync::Arc::new(strukt.clone()));
    let handler_name = format!("{}__{}", c.trait_core, c.name);
    let op_kind = (env.decls.effect(&c.trait_core))
        .and_then(|ed| ed.ops.iter().find(|o| o.name == "call").map(|o| o.kind))
        .unwrap_or(Kind::Tail);
    // The declaration names no region (`Regions::aside`), its struct's the instance's.
    let aside = Closure::self_ty(
        &c.name,
        &c.tparams,
        home.as_ref().map(|_| AMBIENT),
        shows.as_ref().map(|_| AMBIENT),
    );
    let effect_args = |this: Ty, at: &dyn Fn(&Ty) -> Ty| -> Vec<(Ty, Span)> {
        (std::iter::once(this).chain(c.args.iter().map(at)))
            .map(|t| (t, c.span))
            .collect()
    };
    let canon_args = effect_args(aside, &|t| regions.aside(t));
    let handler_args = effect_args(self_ty, &|t| regions.ty(t));
    let canon_tparams = bounds_at(&c.tparams, &|t| regions.aside(t));
    let mut tparams: Vec<TypeParam> = regions.tparams(c.span).collect();
    tparams.extend(bounds_at(&c.tparams, &|t| regions.ty(t)));
    let mut params = vec![Param {
        name: SELF_PARAM.to_string(),
        ty: r.self_ref,
        held: false,
        keep: false,
        group: None,
        mutable: false,
        out: false,
        span: c.span,
        ty_span: c.span,
    }];
    params.extend(c.params.iter().map(|p| Param {
        ty: regions.ty(&p.ty),
        ..p.clone()
    }));
    let handler = HandlerDecl {
        name: handler_name.clone(),
        effect: c.trait_core.clone(),
        caps: c.caps,
        fields: Vec::new(),
        foreign: None,
        attrs: HandlerAttrs::default(),
        clauses: vec![Clause {
            kind: op_kind,
            // A closure has no attribute: native code marks every one `alwaysinline`.
            inline: None,
            op: "call".to_string(),
            params,
            cont: None,
            body: c.body,
            span: c.span,
        }],
        finally: None,
        finally_cap: None,
        span: c.span,
        open: Span::default(),
        tparams,
        effect_args: handler_args,
    };
    let canon = CanonDecl {
        targs: (TypeParam::types(&c.tparams))
            .map(|tp| (Ty::Param(tp.name.clone()), c.span))
            .collect(),
        tparams: canon_tparams,
        effect: c.trait_core,
        effect_span: c.span,
        effect_args: canon_args,
        handler: handler_name,
        handler_span: c.span,
        overrides: Vec::new(),
        span: c.span,
    };
    out.closures.push(Items {
        enclosing,
        strukt,
        handler,
        canon,
    });
}

/// Moves a closure body into its own item: fresh ids, each expression's type and each type
/// written carried over with their regions as the handler names them, and each placeholder
/// replaced by its capture's place under `__self`. A `?`'s error exit (`Output::try_exits`)
/// keeps being one.
struct Renumber<'a> {
    item: ItemId,
    old: &'a [Ty],
    old_values: &'a Bits,
    tys: Vec<Ty>,
    values: Bits,
    blocks: u32,
    captures: &'a [Capture],
    regions: &'a Regions<'a>,
    /// The region of the instance, as the handler names it.
    home: Option<&'a str>,
    self_ref: Ty,
    try_exits: &'a mut HashSet<ExprId>,
}

impl Renumber<'_> {
    fn id(&mut self, ty: Ty) -> ExprId {
        self.tys.push(ty);
        ExprId {
            item: self.item,
            local: self.tys.len() as u32 - 1,
        }
    }

    fn node(&mut self, kind: ExprKind, span: Span, ty: Ty) -> Expr {
        let id = self.id(ty);
        Expr { kind, span, id }
    }

    fn block(&mut self, b: &mut Block) {
        b.id = BlockId {
            item: self.item,
            local: self.blocks,
        };
        self.blocks += 1;
        for s in &mut b.stmts {
            if let Stmt::Let { ty: Some(t), .. } = s {
                *t = self.regions.ty(t);
            }
        }
        ChildMut::Block(b).children(|c| self.child(c));
    }

    /// The type of `c`'s field, its home the instance's.
    fn field_ty(&self, c: &Capture) -> Ty {
        let t = self.regions.ty(&c.field_ty());
        match self.home {
            Some(h) => t.subst_region(HOME, h),
            None => t,
        }
    }

    fn child(&mut self, c: ChildMut<'_>) {
        match c {
            ChildMut::Expr(e) => self.expr(e),
            ChildMut::Block(b) => self.block(b),
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        let ty = self.regions.ty(&self.old[e.id.local as usize]);
        if self.regions.params.is_some() {
            written_tys(e, &mut |t| *t = self.regions.ty(t));
        }
        let was = std::mem::replace(&mut e.id, self.id(ty));
        if self.old_values.contains(was.local) {
            self.values.insert(e.id.local);
        }
        if self.try_exits.remove(&was) {
            self.try_exits.insert(e.id);
        }
        let captures = self.captures;
        let captured = match &e.kind {
            ExprKind::Var(x) => captures.iter().find(|c| c.placeholder == *x),
            _ => None,
        };
        let Some(c) = captured else {
            ChildMut::Expr(e).children(|c| self.child(c));
            return;
        };
        let this = self.node(
            ExprKind::Var(SELF_PARAM.to_string()),
            e.span,
            self.self_ref.clone(),
        );
        let field = ExprKind::Field(Box::new(this), c.field.clone());
        e.kind = match c.mode {
            Mode::Copy => field,
            Mode::Lent => {
                e.id = self.id(self.field_ty(c));
                field
            }
            Mode::Shared | Mode::Mut => {
                let f = self.node(field, e.span, self.field_ty(c));
                ExprKind::Deref(Box::new(f), Vec::new())
            }
        };
    }
}
