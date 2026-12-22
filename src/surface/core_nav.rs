//! Navigation index for a parsed Core W (`.w`) program, built without the checker. Each user
//! identifier is resolved by lexical scope and item tables at the span where the parser read it
//! (`syntax::NameSite`). Prelude items are skipped.

use std::collections::{HashMap, HashSet};

use crate::surface::nav::{Nav, Target, file_span};
use crate::syntax::{
    Block, CapArg, CapArgKind, CapParam, Child, Clause, EffectDecl, EnumDecl, Expr, ExprKind,
    ExternDecl, FactTerm, FieldClause, FieldInit, FileId, FnDecl, Guard, HandlerDecl, ItemRef,
    LimitItem, LoopDomain, NameRole, NameSite, NewInit, Param, Program, Require, SourceMap, Span,
    Stmt, StructDecl, Ty, TypeParam, plain_name,
};

/// Builds the navigation index for the user part of a Core W program from the names its parse
/// read (`syntax::parse_names_into`).
pub fn core_nav(prog: &Program, sm: &SourceMap, names: &[NameSite]) -> Nav {
    let mut w = Walker::new(prog, sm, names);
    w.items(prog);
    w.finish()
}

fn live(span: Span) -> bool {
    span.file == FileId::USER
}

/// The sites of `role` starting in the file-absolute range `[lo, hi)`, in source order.
fn sites_in(
    names: &[NameSite],
    lo: u32,
    hi: u32,
    role: NameRole,
) -> impl Iterator<Item = Span> + '_ {
    let start = names.partition_point(|n| n.span.lo < lo);
    names[start..]
        .iter()
        .take_while(move |n| n.span.lo < hi)
        .filter(move |n| n.role == role)
        .map(|n| n.span)
}

/// A name in lexical scope: a value binder, or a type or region parameter.
struct Bound<'a> {
    name: &'a str,
    types: bool,
    target: Target,
    /// Declared effect of a capability binder, used to resolve `c.op(..)`.
    effect: Option<&'a str>,
    /// User struct type of a value binder, used to resolve `x.f`.
    strukt: Option<&'a str>,
}

struct Walker<'a> {
    sm: &'a SourceMap,
    src: &'a str,
    /// The user file's name sites, in source order.
    names: &'a [NameSite],
    nav: Nav,
    scope: Vec<Bound<'a>>,
    /// Item names in the value namespace: variants, fns, externs, handlers.
    values: HashSet<&'a str>,
    /// Item names in the type namespace: bounds, effects, structs, enums.
    types: HashSet<&'a str>,
    effects: HashSet<&'a str>,
    /// User struct name to its field types.
    structs: HashMap<&'a str, HashMap<&'a str, &'a Ty>>,
    /// Field name to the user structs declaring it.
    owners: HashMap<&'a str, Vec<&'a str>>,
    /// Handler name to the effect it handles.
    handler_effect: HashMap<&'a str, &'a str>,
}

impl<'a> Walker<'a> {
    fn new(prog: &'a Program, sm: &'a SourceMap, names: &'a [NameSite]) -> Self {
        let mut w = Walker {
            sm,
            src: sm.text(FileId::USER).unwrap_or(""),
            names,
            nav: Nav::default(),
            scope: Vec::new(),
            values: HashSet::new(),
            types: HashSet::new(),
            effects: HashSet::new(),
            structs: HashMap::new(),
            owners: HashMap::new(),
            handler_effect: HashMap::new(),
        };
        for i in prog.items().filter(|i| live(i.span())) {
            match i {
                ItemRef::Limit(a) => _ = w.types.insert(&a.name),
                ItemRef::Effect(e) => {
                    w.types.insert(&e.name);
                    w.effects.insert(&e.name);
                }
                ItemRef::Struct(s) => {
                    w.types.insert(&s.name);
                    let fields: HashMap<&str, &Ty> =
                        s.fields.iter().map(|f| (f.name.as_str(), &f.ty)).collect();
                    for &f in fields.keys() {
                        w.owners.entry(f).or_default().push(&s.name);
                    }
                    w.structs.insert(&s.name, fields);
                }
                ItemRef::Enum(e) => {
                    w.types.insert(&e.name);
                    w.values.extend(e.variants.iter().map(|v| v.name.as_str()));
                }
                ItemRef::Fn(f) => _ = w.values.insert(&f.name),
                ItemRef::Extern(x) => _ = w.values.insert(&x.name),
                ItemRef::Handler(h) => {
                    w.values.insert(&h.name);
                    w.handler_effect.insert(&h.name, &h.effect);
                }
                ItemRef::Const(c) => {
                    // An `Array[N] T` length names it from a type.
                    w.values.insert(&c.name);
                    w.types.insert(&c.name);
                }
                ItemRef::Canon(_) => {}
            }
        }
        w
    }

    /// The index of the user file, covered and finished.
    fn finish(mut self) -> Nav {
        self.nav.cover(FileId::USER);
        self.nav.finish();
        self.nav
    }

    /// Runs `f` in a scope of its own: the binders it adds end with it.
    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let mark = self.scope.len();
        f(self);
        self.scope.truncate(mark);
    }

    // ---- name sites ----------------------------------------------------------

    /// The name at the file-absolute span `at`, without a raw identifier's `r#`.
    fn text(&self, at: Span) -> &'a str {
        plain_name(self.src.get(at.lo as usize..at.hi as usize).unwrap_or(""))
    }

    /// `span` (item-relative) as a file-absolute span; `None` outside the user file.
    fn abs(&self, span: Span) -> Option<Span> {
        live(span).then(|| file_span(self.sm, span))
    }

    /// `span`'s file-absolute byte range; empty outside the user file.
    fn bounds(&self, span: Span) -> (u32, u32) {
        self.abs(span).map_or((0, 0), |s| (s.lo, s.hi))
    }

    /// The node's own name of `role`: the first site of `role` in the node's span.
    fn first(&self, span: Span, role: NameRole) -> Option<Span> {
        let (lo, hi) = self.bounds(span);
        sites_in(self.names, lo, hi, role).next()
    }

    // ---- recording -----------------------------------------------------------

    fn use_at(&mut self, at: Option<Span>, target: Option<Target>) {
        if let (Some(at), Some(target)) = (at, target) {
            self.nav.record_use(at, target);
        }
    }

    fn decl_at(&mut self, at: Option<Span>, target: Target) {
        if let Some(at) = at {
            self.nav.record_decl(target, at);
        }
    }

    fn decl_item(&mut self, span: Span, name: &str) {
        let at = self.first(span, NameRole::Decl);
        self.decl_at(at, Target::Item(name.to_string()));
    }

    /// The value an expression's own name reads.
    fn value_ref(&mut self, span: Span, name: &str) {
        let at = self.first(span, NameRole::Ref);
        let target = self.value_target(name);
        self.use_at(at, target);
    }

    /// The struct a literal or `new` names.
    fn type_ref(&mut self, span: Span, name: &str) {
        let at = self.first(span, NameRole::Ref);
        let target = self.type_target(name);
        self.use_at(at, target);
    }

    fn bind_value(&mut self, at: Option<Span>, effect: Option<&'a str>, strukt: Option<&'a str>) {
        let Some(at) = at else { return };
        self.nav.record_decl(Target::Local(at), at);
        self.scope.push(Bound {
            name: self.text(at),
            types: false,
            target: Target::Local(at),
            effect,
            strukt,
        });
    }

    fn bind_type(&mut self, at: Option<Span>) {
        let Some(at) = at else { return };
        self.nav.record_decl(Target::TypeParam(at), at);
        self.scope.push(Bound {
            name: self.text(at),
            types: true,
            target: Target::TypeParam(at),
            effect: None,
            strukt: None,
        });
    }

    // ---- scope ---------------------------------------------------------------

    /// Innermost value binder (`types == false`) or type binder (`types == true`) named `name`.
    fn binder(&self, name: &str, types: bool) -> Option<&Bound<'a>> {
        self.scope
            .iter()
            .rev()
            .find(|b| b.types == types && b.name == name)
    }

    fn value_target(&self, name: &str) -> Option<Target> {
        if let Some(b) = self.binder(name, false) {
            return Some(b.target.clone());
        }
        self.values
            .contains(name)
            .then(|| Target::Item(name.to_string()))
    }

    fn type_target(&self, name: &str) -> Option<Target> {
        if let Some(b) = self.binder(name, true) {
            return Some(b.target.clone());
        }
        self.types
            .contains(name)
            .then(|| Target::Item(name.to_string()))
    }

    /// A region name: any bound name, such as a type-level region or a capability.
    fn lookup(&self, name: &str) -> Option<Target> {
        self.scope
            .iter()
            .rev()
            .find(|b| b.name == name)
            .map(|b| b.target.clone())
    }

    // ---- types ---------------------------------------------------------------

    fn types_span(&mut self, span: Span) {
        if let Some(s) = self.abs(span) {
            self.types_range(s.lo, s.hi);
        }
    }

    fn types_each(&mut self, list: &[(Ty, Span)]) {
        for (_, sp) in list {
            self.types_span(*sp);
        }
    }

    /// Resolves the type, effect and region names in `[lo, hi)`. The `for<..>` binders there
    /// are scoped to this range.
    fn types_range(&mut self, lo: u32, hi: u32) {
        self.scoped(|w| {
            for at in sites_in(w.names, lo, hi, NameRole::ForBinder) {
                w.bind_type(Some(at));
            }
            for at in sites_in(w.names, lo, hi, NameRole::Type) {
                let target = w.type_target(w.text(at));
                w.use_at(Some(at), target);
            }
        });
    }

    /// Resolves the type-namespace names in an item's header (`NameRole::Header`).
    fn header_refs(&mut self, span: Span) {
        let (lo, hi) = self.bounds(span);
        for at in sites_in(self.names, lo, hi, NameRole::Header) {
            let target = self.type_target(self.text(at));
            self.use_at(Some(at), target);
        }
    }

    fn tparams(&mut self, tps: &[TypeParam]) {
        for tp in tps {
            let at = self.first(tp.span, NameRole::Decl);
            self.bind_type(at);
        }
        for tp in tps {
            if let Some((_, sp)) = &tp.default {
                self.types_span(*sp);
            }
        }
    }

    /// User struct behind a type, peeling pointer-like wrappers.
    fn ty_struct(&self, ty: &Ty) -> Option<&'a str> {
        match ty {
            Ty::Named(n, _, _) => self.struct_named(n),
            Ty::Boxed(_, t)
            | Ty::Borrow(_, t, _)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t) => self.ty_struct(t),
            _ => None,
        }
    }

    /// The user struct named `name`.
    fn struct_named(&self, name: &str) -> Option<&'a str> {
        self.structs.get_key_value(name).map(|(&s, _)| s)
    }

    fn field_ty(&self, strukt: &str, field: &str) -> Option<&'a Ty> {
        self.structs.get(strukt)?.get(field).copied()
    }

    /// Struct declaring field `f`: the known base struct, or the unique owner when the
    /// base type is unknown.
    fn field_owner(&self, base: Option<&'a str>, f: &str) -> Option<&'a str> {
        match base {
            Some(s) => self.field_ty(s, f).map(|_| s),
            None => match self.owners.get(f)?.as_slice() {
                &[only] => Some(only),
                _ => None,
            },
        }
    }

    /// User struct type of an expression, when evident from binders or field types.
    fn expr_struct(&self, e: &Expr) -> Option<&'a str> {
        match &e.kind {
            ExprKind::Var(n) => self.binder(n, false).and_then(|b| b.strukt),
            ExprKind::Field(base, f) => {
                let s = self.expr_struct(base)?;
                self.ty_struct(self.field_ty(s, f)?)
            }
            ExprKind::Borrow(_, b) | ExprKind::Deref(b, _) => self.expr_struct(b),
            ExprKind::New {
                init: NewInit::Value(x),
                ..
            } => self.expr_struct(x),
            ExprKind::StructLit(n, _, _) | ExprKind::New { name: n, .. } => self.struct_named(n),
            _ => None,
        }
    }

    // ---- binders -------------------------------------------------------------

    fn bind_caps(&mut self, caps: &'a [CapParam]) {
        for c in caps {
            self.types_span(c.span);
            let at = c.binder.and_then(|sp| self.abs(sp));
            self.bind_value(at, Some(&c.effect), None);
        }
    }

    fn bind_params(&mut self, params: &[Param]) {
        for p in params {
            self.types_span(p.ty_span);
            let at = self.first(p.span, NameRole::Decl);
            let strukt = self.ty_struct(&p.ty);
            self.bind_value(at, None, strukt);
        }
    }

    // ---- requires and invariants --------------------------------------------

    /// The names of fact `r`, after the `skip` its guard's binder takes: each term's path, then
    /// its `const`s.
    fn fact(&mut self, r: &Require, root: Option<&'a str>, skip: usize) {
        let (lo, hi) = self.bounds(r.span);
        let segs: Vec<Span> = sites_in(self.names, lo, hi, NameRole::Fact).collect();
        let segs = &segs[skip.min(segs.len())..];
        let names = |t: &FactTerm| t.path.len() + t.consts.len();
        let (lhs, rhs) = segs.split_at(names(&r.lhs).min(segs.len()));
        self.fact_term(lhs, &r.lhs, root);
        self.fact_term(rhs, &r.rhs, root);
    }

    fn fact_term(&mut self, sites: &[Span], t: &FactTerm, root: Option<&'a str>) {
        let (path, rest) = sites.split_at(t.path.len().min(sites.len()));
        self.fact_path(path, &t.path, root);
        for (c, &at) in t.consts.iter().zip(rest) {
            let target = self.value_target(&c.name);
            self.use_at(Some(at), target);
        }
    }

    /// Resolves the segments of a fact path, read at `sites`. The first segment is a binder
    /// when there is no `root` struct, otherwise a field of the current owner, which advances
    /// along each field's struct type.
    fn fact_path(&mut self, sites: &[Span], path: &[String], root: Option<&'a str>) {
        let mut owner = root;
        for (i, (seg, &at)) in path.iter().zip(sites).enumerate() {
            if i == 0 && owner.is_none() {
                let (target, strukt) = match self.binder(seg, false) {
                    Some(b) => (Some(b.target.clone()), b.strukt),
                    None => (None, None),
                };
                self.use_at(Some(at), target);
                owner = strukt;
                continue;
            }
            let Some(s) = owner.take() else { break };
            let Some(ty) = self.field_ty(s, seg) else {
                break;
            };
            owner = self.ty_struct(ty);
            self.use_at(Some(at), Some(Target::Field(s.to_string(), seg.clone())));
        }
    }

    // ---- items ---------------------------------------------------------------

    fn items(&mut self, prog: &'a Program) {
        for i in prog.items().filter(|i| live(i.span())) {
            match i {
                ItemRef::Effect(e) => self.effect(e),
                ItemRef::Limit(b) => self.bound_item(b),
                ItemRef::Enum(e) => self.enumeration(e),
                ItemRef::Struct(s) => self.structure(s),
                ItemRef::Fn(f) => self.func(f),
                ItemRef::Extern(x) => self.external(x),
                ItemRef::Handler(h) => self.handler(h),
                ItemRef::Const(c) => {
                    self.decl_item(c.span, &c.name);
                    self.types_span(c.ty_span);
                    self.block(&c.body);
                }
                ItemRef::Canon(_) => {}
            }
        }
    }

    fn effect(&mut self, e: &EffectDecl) {
        self.decl_item(e.span, &e.name);
        self.scoped(|w| {
            w.tparams(&e.tparams);
            for op in &e.ops {
                let at = w.first(op.span, NameRole::Decl);
                w.decl_at(at, Target::Op(e.name.clone(), op.name.clone()));
                for p in &op.params {
                    w.types_span(p.ty_span);
                }
                w.types_span(op.ret_span);
            }
        });
    }

    fn bound_item(&mut self, a: &LimitItem) {
        self.decl_item(a.span, &a.name);
        self.header_refs(a.span);
    }

    fn enumeration(&mut self, e: &EnumDecl) {
        self.decl_item(e.span, &e.name);
        self.scoped(|w| {
            w.tparams(&e.tparams);
            for v in &e.variants {
                w.decl_item(v.span, &v.name);
                w.types_each(&v.fields);
            }
        });
    }

    fn func(&mut self, f: &'a FnDecl) {
        self.decl_item(f.span, &f.name);
        self.scoped(|w| {
            w.tparams(&f.tparams);
            w.bind_caps(&f.caps);
            w.bind_params(&f.params);
            w.types_span(f.ret_span);
            w.header_refs(f.span);
            for r in &f.requires {
                w.fact(r, None, 0);
            }
            for e in &f.ensures {
                w.fact(&e.fact, None, usize::from(e.guard.is_some()));
            }
            w.block(&f.body);
        });
    }

    fn external(&mut self, x: &'a ExternDecl) {
        self.decl_item(x.span, &x.name);
        self.scoped(|w| {
            w.bind_params(&x.params);
            w.types_span(x.ret_span);
            w.header_refs(x.span);
            x.body.iter().for_each(|b| w.block(b));
        });
    }

    fn structure(&mut self, s: &'a StructDecl) {
        self.decl_item(s.span, &s.name);
        self.scoped(|w| {
            w.tparams(&s.tparams);
            for f in &s.fields {
                let at = w.first(f.span, NameRole::Decl);
                w.decl_at(at, Target::Field(s.name.clone(), f.name.clone()));
                w.types_span(f.ty_span);
            }
            for r in &s.invariant {
                w.fact(r, Some(&s.name), 0);
            }
            w.header_refs(s.span);
            if let Some(a) = &s.on_abort {
                let at = w.first(s.span, NameRole::Ref);
                let target = w.value_target(a);
                w.use_at(at, target);
            }
            if let Some(drop) = &s.drop {
                w.scoped(|w| {
                    w.bind_caps(&drop.caps);
                    w.block(&drop.body);
                });
            }
        });
    }

    fn handler(&mut self, h: &'a HandlerDecl) {
        self.decl_item(h.span, &h.name);
        self.scoped(|w| {
            w.tparams(&h.tparams);
            w.bind_caps(&h.caps);
            w.types_each(&h.effect_args);
            if w.effects.contains(h.effect.as_str()) {
                let at = w.first(h.span, NameRole::Header);
                w.use_at(at, Some(Target::Item(h.effect.clone())));
            }
            if let Some(r) = &h.attrs.region_from {
                let at = w.first(h.span, NameRole::Ref);
                let target = w.lookup(r);
                w.use_at(at, target);
            }
            w.bind_params(&h.fields);
            for c in &h.clauses {
                w.clause(&h.effect, c);
            }
            if let Some(fb) = &h.finally {
                w.scoped(|w| {
                    if h.finally_cap.is_some() {
                        // `finally[c]` is the last binder before the finally block.
                        let (lo, _) = w.bounds(h.span);
                        let (end, _) = w.bounds(fb.span);
                        let at = sites_in(w.names, lo, end, NameRole::Bind).last();
                        w.bind_value(at, Some(&h.effect), None);
                    }
                    w.block(fb);
                });
            }
        });
    }

    fn clause(&mut self, effect: &str, c: &'a Clause) {
        if self.effects.contains(effect) {
            let at = self.first(c.span, NameRole::Op);
            self.use_at(at, Some(Target::Op(effect.to_string(), c.op.clone())));
        }
        self.scoped(|w| {
            w.bind_params(&c.params);
            if c.cont.is_some() {
                let at = w.first(c.span, NameRole::Bind);
                w.bind_value(at, None, None);
            }
            w.block(&c.body);
        });
    }

    // ---- blocks and expressions ---------------------------------------------

    fn block(&mut self, b: &'a Block) {
        self.scoped(|w| {
            for s in &b.stmts {
                match s {
                    Stmt::Let {
                        ty,
                        ty_span,
                        init,
                        span,
                        ..
                    } => {
                        w.expr(init);
                        if ty.is_some() {
                            w.types_span(*ty_span);
                        }
                        let at = w.first(*span, NameRole::Decl);
                        let strukt = match ty {
                            Some(t) => w.ty_struct(t),
                            None => w.expr_struct(init),
                        };
                        w.bind_value(at, None, strukt);
                    }
                    Stmt::Expr(e) => w.expr(e),
                }
            }
            if let Some(t) = &b.tail {
                w.expr(t);
            }
        });
    }

    fn cap_args(&mut self, caps: &[CapArg]) {
        for c in caps {
            let at = self.first(c.span, NameRole::Cap);
            let target = match &c.kind {
                CapArgKind::Name(n) => self.value_target(n),
                CapArgKind::Region(r, _) => self.lookup(r),
            };
            self.use_at(at, target);
        }
    }

    fn field_inits(&mut self, strukt: &str, fields: &'a [FieldInit]) {
        for fi in fields {
            if self.field_ty(strukt, &fi.name).is_some() {
                let at = self.abs(fi.span);
                self.use_at(at, Some(Target::Field(strukt.to_string(), fi.name.clone())));
            }
            self.expr(&fi.value);
        }
    }

    /// `c.op(..)`: the capability use, and the operation when its effect is user-defined.
    fn perform(&mut self, span: Span, cap: &str, op: &str) {
        let Some(b) = self.binder(cap, false) else {
            return;
        };
        let cap_target = Some(b.target.clone());
        let effect = b.effect.filter(|e| self.effects.contains(e));
        let cap_at = self.first(span, NameRole::Ref);
        self.use_at(cap_at, cap_target);
        if let Some(eff) = effect {
            let at = self.first(span, NameRole::Op);
            self.use_at(at, Some(Target::Op(eff.to_string(), op.to_string())));
        }
    }

    /// The names `e` reads and binds; the kinds not listed only hold operands and blocks.
    fn expr(&mut self, e: &'a Expr) {
        match &e.kind {
            ExprKind::Var(n)
            | ExprKind::Const(n, _)
            | ExprKind::Discard(n)
            | ExprKind::Forget(n)
            | ExprKind::Cancel(n)
            | ExprKind::Resume(n, _) => self.value_ref(e.span, n),
            ExprKind::StructLit(n, targs, fields) => {
                self.type_ref(e.span, n);
                self.types_each(targs);
                return self.field_inits(n, fields);
            }
            ExprKind::Dyn { cap, .. } => self.cap_args(std::slice::from_ref(cap)),
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                self.cap_args(std::slice::from_ref(cap));
                return match init {
                    NewInit::Struct(fields) => {
                        self.type_ref(e.span, name);
                        self.types_each(targs);
                        self.field_inits(name, fields);
                    }
                    NewInit::Variant(args) => {
                        self.value_ref(e.span, name);
                        self.types_each(targs);
                        args.iter().flatten().for_each(|a| self.expr(a));
                    }
                    NewInit::Value(x) => self.expr(x),
                };
            }
            ExprKind::Field(base, f) => {
                self.expr(base);
                let owner = self.expr_struct(base);
                if let Some(s) = self.field_owner(owner, f) {
                    // The accessed field is the last one in the access's span.
                    let (lo, hi) = self.bounds(e.span);
                    let at = sites_in(self.names, lo, hi, NameRole::Field).last();
                    self.use_at(at, Some(Target::Field(s.to_string(), f.clone())));
                }
                return;
            }
            ExprKind::Deref(_, caps) => self.cap_args(caps),
            ExprKind::Call {
                callee,
                targs,
                caps,
                ..
            } => {
                self.value_ref(e.span, callee);
                self.types_each(targs);
                self.cap_args(caps);
            }
            ExprKind::Perform { cap, op, .. } => self.perform(e.span, cap, op),
            ExprKind::With {
                handler,
                handler_span,
                targs,
                caps,
                args,
                body,
                ..
            } => {
                self.types_each(targs);
                self.cap_args(caps);
                for a in args {
                    self.expr(a);
                }
                let effect = self.handler_effect.get(handler.as_str()).copied();
                let target = effect.map(|_| Target::Item(handler.clone()));
                let handler_at = self.abs(*handler_span);
                self.use_at(handler_at, target);
                return self.scoped(|w| {
                    let cap_at = w.first(e.span, NameRole::Bind);
                    w.bind_value(cap_at, effect, None);
                    w.block(body);
                });
            }
            ExprKind::Activate { region, .. } => {
                let at = self.first(e.span, NameRole::Ref);
                let target = self.lookup(region);
                self.use_at(at, target);
            }
            ExprKind::Destroy { caps, var } => {
                if let Some(cs) = caps {
                    self.cap_args(cs);
                }
                self.value_ref(e.span, var);
            }
            ExprKind::OnAbort(x, Guard::Canonical(name, sp)) => {
                self.expr(x);
                let at = self.abs(*sp);
                let target = self.value_target(name);
                return self.use_at(at, target);
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                body,
                ..
            } => {
                return self.scoped(|w| {
                    let (lo, _) = w.bounds(e.span);
                    let (end, _) = w.bounds(body.span);
                    // The `for<..>` regions are the closure's first declarations.
                    for at in sites_in(w.names, lo, end, NameRole::Decl).take(rparams.len()) {
                        w.bind_type(Some(at));
                    }
                    w.bind_caps(caps);
                    w.bind_params(params);
                    // The return type follows the parameters, or the capabilities.
                    let header = params.last().map(|p| p.span);
                    let ret_lo = header
                        .or_else(|| caps.last().map(|c| c.span))
                        .map_or(lo, |s| w.bounds(s).1);
                    w.types_range(ret_lo, end);
                    w.block(body);
                });
            }
            ExprKind::Par {
                cap,
                cap_span,
                n,
                body,
                ..
            } => {
                let at = self.abs(*cap_span);
                let target = self.value_target(cap);
                self.use_at(at, target);
                self.expr(n);
                return self.scoped(|w| {
                    let var_at = w.first(e.span, NameRole::Bind);
                    w.bind_value(var_at, None, None);
                    w.block(body);
                });
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scoped(|w| {
                        for p in &arm.pats {
                            if w.values.contains(p.variant.as_str()) {
                                let at = w.abs(p.variant_span);
                                w.use_at(at, Some(Target::Item(p.variant.clone())));
                            }
                            for (_, sp) in &p.binders {
                                let at = w.abs(*sp);
                                w.bind_value(at, None, None);
                            }
                        }
                        w.expr(&arm.body);
                    });
                }
                return;
            }
            ExprKind::Hole(_, Some((_, sp))) => self.types_span(*sp),
            ExprKind::WithCanon {
                effect,
                effect_span,
                targs,
                caps,
                body,
                ..
            } => {
                self.types_span(*effect_span);
                self.types_each(targs);
                self.cap_args(caps);
                return self.scoped(|w| {
                    let cap_at = w.first(e.span, NameRole::Bind);
                    w.bind_value(cap_at, Some(effect.as_str()), None);
                    w.block(body);
                });
            }
            ExprKind::For {
                var_span,
                lo,
                hi,
                body,
                ..
            } => {
                self.expr(lo);
                self.expr(hi);
                return self.scoped(|w| {
                    w.bind_value(w.abs(*var_span), None, None);
                    w.block(body);
                });
            }
            ExprKind::FieldLoop {
                var_span: binder,
                domain,
                body,
                ..
            }
            | ExprKind::ReflectLit {
                clause:
                    Some(FieldClause {
                        field_span: binder,
                        value: body,
                        ..
                    }),
                domain,
            } => {
                if let LoopDomain::Variants(_, sp) | LoopDomain::Fields(_, sp) = domain {
                    self.types_span(*sp);
                }
                return self.scoped(|w| {
                    w.bind_type(w.abs(*binder));
                    w.block(body);
                });
            }
            ExprKind::VariantMatch {
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee);
                self.scoped(|w| {
                    if let Some((_, sp)) = binder {
                        let at = w.abs(*sp);
                        w.bind_value(at, None, None);
                    }
                    w.expr(then);
                });
                return self.expr(otherwise);
            }
            ExprKind::ReflectMatch {
                scrutinee,
                variant_span,
                binder,
                arm,
                ..
            } => {
                self.expr(scrutinee);
                return self.scoped(|w| {
                    w.bind_type(w.abs(*variant_span));
                    if let Some((_, sp)) = binder {
                        let at = w.abs(*sp);
                        w.bind_value(at, None, None);
                    }
                    w.expr(arm);
                });
            }
            _ => {}
        }
        Child::Expr(e).children(|c| match c {
            Child::Expr(x) => self.expr(x),
            Child::Block(b) => self.block(b),
        });
    }
}
