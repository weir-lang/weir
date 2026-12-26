//! Passes 5 to 7: the bodies. A handler's and a trait impl's clauses (`ClauseSetup`), a
//! struct's drop glue, a function's, an extern's and a const's body, each through one
//! `BodyLowerer`; a function left without its body (`opaque_fn`).

use super::impls::clause_methods;
use super::sigs::self_param;
use super::*;

/// Whose clauses a `ClauseSetup` lowers: an impl's, `Self` its target type, or a handler's, its
/// answer inferred (when undeclared) from a variable at the handler's name.
enum SetupOf {
    Impl(Ty),
    Handler(Span),
}

/// What lowering a handler's clauses needs besides their bodies: its signature (which the output
/// declaration owns; the environment keeps its own), its effect's declaration, and the effect's
/// arguments, defaults filled, and as a substitution for the effect's type parameters.
struct ClauseSetup {
    hsig: HandlerSig,
    effect: Option<Arc<EffectDecl>>,
    args: Vec<Ty>,
    sub: Vec<(String, Ty)>,
    /// The position of each op of `effect`, by name (the first so named).
    op_ix: HashMap<String, usize>,
}

impl ClauseSetup {
    fn new(env: &Env, handler: &str) -> Self {
        let hsig = HandlerSig::clone(env.decls.handler(handler).expect("declared"));
        let effect = env.decls.effect(&hsig.effect).cloned();
        let written = hsig.effect_args.iter().map(|(t, _)| t.clone()).collect();
        let args = env.decls.effect_args(&hsig.effect, written);
        let sub = (effect.as_ref())
            .map(|ed| subst_for(&ed.tparams, &args))
            .unwrap_or_default();
        let op_ix = (effect.as_ref())
            .map(|ed| first_index(&ed.ops, |o| &o.name))
            .unwrap_or_default()
            .into_iter()
            .map(|(n, i)| (n.to_string(), i))
            .collect();
        ClauseSetup {
            hsig,
            effect,
            args,
            sub,
            op_ix,
        }
    }

    /// The declaration of op `name`, which the effect may lack.
    fn op(&self, name: &str) -> Option<&OpDecl> {
        let i = *self.op_ix.get(name)?;
        self.effect.as_ref()?.ops.get(i)
    }

    /// What `op` returns in this instance; `Unit` for an undeclared op.
    fn ret(&self, op: Option<&OpDecl>) -> Ty {
        op.map_or(Ty::Unit, |o| o.ret.subst_ty(&self.sub))
    }

    /// The kind of the handler's clause for op `name` (`tail` when it has none).
    fn kind(&self, name: &str) -> Kind {
        (self.hsig.clause_kinds.get(name))
            .copied()
            .unwrap_or(Kind::Tail)
    }

    /// The answer type the handler declares, if any.
    fn answer(&self) -> Option<ITy> {
        match &self.hsig.answer {
            HandlerAnswer::Declared(t) => Some(ITy::from_ty(t)),
            HandlerAnswer::Open | HandlerAnswer::Inferred(_) => None,
        }
    }

    /// What op `name` of the handler's effect names, for navigation.
    fn op_target(&self, name: &str) -> Target {
        Target::Op(self.hsig.effect.clone(), name.to_string())
    }

    /// The capability `finally[name]` binds: the handler's own effect at its arguments.
    fn finally_cap(&self, name: &ast::Ident) -> CapEntry {
        let core = self.hsig.finally_cap.as_ref().unwrap_or(&name.name);
        CapEntry {
            arg_kind: CapArgKind::Name(core.clone()),
            name: Some(name.name.clone()),
            effect: CapEffect::of(&self.hsig.effect),
            args: self.args.iter().map(ITy::from_ty).collect(),
            region: None,
            owner_local: None,
            binder: Some(name.span),
            from: CapFrom::Given,
        }
    }

    /// The lowerer of the clause bodies of item `item`, with the handler's capabilities in
    /// scope: an impl's, `Self` its target, or a handler's, its answer declared or inferred
    /// from a variable at `at`.
    fn lowerer<'a>(&self, env: &'a mut Env, item: ItemId, of: SetupOf) -> BodyLowerer<'a> {
        let h = &self.hsig;
        let (self_ty, of) = match of {
            SetupOf::Impl(self_ty) => (Some(self_ty), BodyOf::Other),
            SetupOf::Handler(at) => {
                let of = BodyOf::Handler {
                    name: h.name.clone(),
                    fields: h.fields.clone(),
                    answer: self.answer(),
                    at,
                };
                (None, of)
            }
        };
        let cx = BodyContext {
            item,
            tparams: &h.tparams,
            caps: &h.caps,
            self_ty,
            of,
        };
        BodyLowerer::open(env, cx)
    }

    /// Lowers and binds a clause's parameters; an unwritten type, which only a handler clause's
    /// parameter may have (an impl method's are typed), is that of `op`'s parameter `i` in this
    /// instance. A parameter `op`'s signature names (a borrow's origin, an `ensures`) is read:
    /// the clause answers that contract.
    fn lower_params(
        &self,
        bl: &mut BodyLowerer<'_>,
        params: &[ast::Param],
        self_ty: Option<&Ty>,
        op: Option<&OpDecl>,
        out: &mut Vec<Param>,
    ) {
        let twice = super::super::expr::listed_twice(params.iter().map(|p| p.name.name.as_str()));
        for (i, p) in params.iter().enumerate() {
            let ty = match &p.ty {
                Some(t) => bl.lower_param_ty(t, self_ty),
                None => (op.and_then(|o| o.params.get(i)))
                    .map_or(Ty::Error, |op_p| op_p.ty.subst_ty(&self.sub)),
            };
            let (name, at) = (&p.name.name, Some(p.name.span));
            let core = bl.bind_listed_param(&twice, name, at, ITy::from_ty(&ty));
            out.push(Param {
                name: core,
                ty,
                held: false,
                keep: false,
                group: None,
                mutable: false,
                out: p.out,
                span: p.span,
                ty_span: p.ty.as_ref().map_or(p.span, |t| t.span),
            });
        }
        if let Some(o) = op {
            // An impl method's receiver is the op's first parameter and none of `params`.
            let skip = o.params.len().saturating_sub(params.len());
            let mut roots = Vec::new();
            let tys = (o.params.iter().map(|p| &p.ty)).chain([&o.ret]);
            let facts = o.ensures.iter().map(|e| &e.fact);
            super::super::unused::named_roots(tys, facts, &mut roots);
            for (k, op_p) in o.params.iter().enumerate().skip(skip) {
                if roots.contains(&op_p.name.as_str()) {
                    bl.read_local(&params[k - skip].name.name);
                }
            }
        }
    }

    /// The handler's declaration, with `clauses` and `finally`.
    fn finish(self, clauses: Vec<Clause>, finally: Option<crate::syntax::Block>) -> HandlerDecl {
        let h = self.hsig;
        HandlerDecl {
            name: h.name,
            effect: h.effect,
            caps: h.caps,
            fields: h.fields,
            attrs: h.attrs,
            clauses,
            finally,
            foreign: h.foreign,
            finally_cap: h.finally_cap,
            span: h.span,
            open: Span::default(),
            tparams: h.tparams,
            effect_args: h.effect_args,
        }
    }
}

pub(super) fn lower_trait_impl_item(
    env: &mut Env,
    out: &mut Output,
    task: &TraitImplTask<'_>,
) -> HandlerDecl {
    let setup = ClauseSetup::new(env, &task.handler_name);
    for m in clause_methods(task.imp) {
        env.nav
            .record_use(m.name.span, setup.op_target(&m.name.name));
    }
    let mut bl = setup.lowerer(env, task.item_id, SetupOf::Impl(task.self_ty.clone()));

    let mut clauses = Vec::new();
    for m in clause_methods(task.imp) {
        let op = setup.op(&m.name.name);
        let op_ret = ITy::from_ty(&setup.ret(op));
        let spec = BodySpec {
            ret: &op_ret,
            method: m.recv.is_some(),
            tail: false,
            scoped: true,
        };
        let mut core_params = Vec::new();
        let bind = |bl: &mut BodyLowerer<'_>| {
            if let Some(recv) = &m.recv {
                let p = self_param(recv, &task.self_ty);
                bl.bind_local(SELF_PARAM, None, ITy::from_ty(&p.ty));
                core_params.push(p);
            }
            let self_ty = Some(&task.self_ty);
            bl.report_shared_binders(&m.params, &m.body);
            setup.lower_params(bl, &m.params, self_ty, op, &mut core_params);
        };
        let body_block = bl.lower_body(spec, bind, &m.body, |_, _| {});

        clauses.push(Clause {
            kind: op.map_or(Kind::Tail, |o| o.kind),
            inline: m.inline.map(|(h, _)| h),
            op: m.name.name.clone(),
            params: core_params,
            cont: None,
            body: body_block,
            span: m.body.span,
        });
    }

    bl.close(out);
    setup.finish(clauses, None)
}

/// Lowers handler `h`'s clauses and `finally` as Core W handler `core_name`. A `glue` handler is
/// one an effect-generic handler's instance generated (surface.md §3): it records no use for
/// navigation, and each error a clause meets names the clause, being at the `with` it serves.
pub(super) fn lower_handler_item(
    env: &mut Env,
    out: &mut Output,
    item_id: ItemId,
    core_name: &str,
    h: &ast::Handler,
    glue: bool,
) -> HandlerDecl {
    let setup = ClauseSetup::new(env, core_name);
    if !glue {
        for cl in &h.clauses {
            env.nav.record_use(cl.op.span, setup.op_target(&cl.op.name));
        }
    }
    let declared = setup.answer();
    let mut bl = setup.lowerer(env, item_id, SetupOf::Handler(h.name.span));
    let answer = bl
        .answer()
        .expect("a handler's lowerer has its answer")
        .clone();

    let forwards: Vec<ast::Clause> = (h.forward.iter())
        .flat_map(|f| {
            let passed = &setup.hsig.forwarded;
            (passed.ops.iter().filter_map(|n| setup.op(n)))
                .map(|op| forward::clause(f, &passed.cap, op))
        })
        .collect();
    let mut clauses = Vec::new();
    for cl in h.clauses.iter().chain(&forwards) {
        let mark = bl.report_mark();
        let op = setup.op(&cl.op.name);
        let kind = setup.kind(&cl.op.name);
        let op_ret = setup.ret(op);
        // A clause without `cont` answers its op with its value (surface.md §3).
        let answers = cl.cont.is_none() && matches!(kind, Kind::Linear | Kind::Once);
        let clause_ret = match kind {
            Kind::Tail | Kind::Fallible => ITy::from_ty(&op_ret),
            _ if answers => ITy::from_ty(&op_ret),
            Kind::Raise | Kind::Linear | Kind::Once => answer.clone(),
            Kind::Terminal => ITy::Never,
        };
        let spec = BodySpec {
            ret: &clause_ret,
            method: false,
            tail: false,
            scoped: true,
        };
        let mut core_params = Vec::new();
        let mut cont = None;
        let bind = |bl: &mut BodyLowerer<'_>| {
            setup.lower_params(bl, &cl.params, None, op, &mut core_params);
            cont = cl.cont.as_ref().map(|k| {
                let cont_ty = ITy::Cont(Box::new(ITy::from_ty(&op_ret)), kind);
                bl.bind_param(&k.name, Some(k.span), cont_ty)
            });
        };
        let mismatch = |bl: &mut BodyLowerer<'_>, found: ITy| {
            if answers {
                let at = cl.body.tail.as_ref().map_or(cl.span, |t| t.span);
                bl.answers_other(&cl.op.name, &clause_ret, &found, at);
            } else if let Some(t) = &declared
                && matches!(kind, Kind::Raise | Kind::Linear | Kind::Once)
            {
                let msg = format!("this clause answers `{found}`; the handler declares `-> {t}`");
                bl.err(SRule::Type, cl.span, msg);
            }
        };
        let mut body_block = bl.lower_body(spec, bind, &cl.body, mismatch);
        if answers {
            let k = bl.answer_op(&mut body_block, &op_ret, kind, &cl.op.name);
            cont = Some(k);
        }
        if let Some(f) = h.forward.as_ref().filter(|f| f.span == cl.span) {
            let note = format!(" (`..{}` forwards `{}`)", f.cap, cl.op.name);
            bl.note_since(mark, &note);
        }
        if glue {
            let note = format!(" (`{core_name}`'s clause for op `{}`)", cl.op.name);
            bl.note_since(mark, &note);
        }

        clauses.push(Clause {
            kind,
            inline: cl.inline.map(|(h, _)| h),
            op: cl.op.name.clone(),
            params: core_params,
            cont,
            body: body_block,
            span: cl.span,
        });
    }

    let finally = h.finally.as_ref().map(|fin| {
        let spec = BodySpec {
            ret: &ITy::Unit,
            method: false,
            tail: false,
            scoped: true,
        };
        let bind = |bl: &mut BodyLowerer<'_>| {
            if let Some(c) = &fin.cap {
                bl.bind_cap(setup.finally_cap(c));
            }
        };
        bl.lower_body(spec, bind, &fin.body, |_, _| {})
    });

    let inferred = bl.close(out);
    if !glue {
        env.records.handler_attr(core_name.to_string(), h.attr_at);
        let allocates = setup.hsig.caps.iter().any(|c| c.effect == "Alloc");
        if let Some(fix) = (!allocates).then(|| forward::row_fix(h, "Alloc")).flatten() {
            env.records.alloc_row(item_id, fix);
        }
    }

    if let Some(ans) = inferred
        && let Some(hs) = env.decls.handler_mut(core_name)
    {
        Arc::make_mut(hs).answer = HandlerAnswer::Inferred(ans);
    }
    setup.finish(clauses, finally)
}

pub(super) fn lower_struct_item(
    env: &mut Env,
    out: &mut Output,
    item_id: ItemId,
    core_name: &str,
    s: &ast::Struct,
) -> StructDecl {
    let mut sd = StructDecl::clone(env.decls.struct_decl(core_name).expect("declared"));
    if let Some(d) = &s.drop {
        let caps = env.decls.drop_caps(core_name).cloned().unwrap_or_default();
        let self_args: Vec<Ty> = TpNames::of(&sd.tparams)
            .into_iter()
            .map(Ty::Param)
            .collect();
        let homed = env.decls.is_homed(&sd.name);
        let self_ty = Ty::Named(
            sd.name.as_str().into(),
            homed.then(|| HOME.into()),
            self_args,
        );
        let cx = BodyContext {
            item: item_id,
            tparams: &sd.tparams,
            caps: &caps,
            self_ty: Some(self_ty),
            of: BodyOf::Drop,
        };
        let mut bl = BodyLowerer::open(env, cx);
        let spec = BodySpec {
            ret: &ITy::Unit,
            method: false,
            tail: false,
            scoped: true,
        };
        let body = bl.lower_body(spec, |_| {}, &d.body, |_, _| {});
        bl.close(out);
        sd.drop = Some(DropDecl { caps, body });
    }
    sd
}

pub(super) fn lower_extern_item(
    env: &mut Env,
    out: &mut Output,
    item_id: ItemId,
    core_name: &str,
    x: &ast::Extern,
) -> ExternDecl {
    let mut ext = ExternDecl::clone(env.decls.extern_decl(core_name).expect("declared"));
    let ret_ity = ITy::from_ty(&ext.ret);
    let cx = BodyContext {
        item: item_id,
        tparams: &[],
        caps: &[],
        self_ty: None,
        of: BodyOf::Other,
    };
    let mut bl = BodyLowerer::open(env, cx);
    let binders = first_binders(&x.params);
    for (p, q) in ext.params.iter().zip(&x.params) {
        bl.unjudged(|bl| bind_param(bl, &binders, &q.name.name, p));
    }
    // An authority extern (`;`) has no body: its model is its effect's `model` handler.
    if let Some(xb) = &x.body {
        let spec = BodySpec {
            ret: &ret_ity,
            method: false,
            tail: false,
            scoped: false,
        };
        ext.body = Some(bl.lower_body(spec, |_| {}, xb, |_, _| {}));
    }
    bl.close(out);
    ext
}

/// The binder of each name the written parameters `params` give: the first so named.
pub(super) fn first_binders(params: &[ast::Param]) -> HashMap<&str, Span> {
    let mut out = HashMap::with_capacity(params.len());
    for q in params {
        out.entry(q.name.name.as_str()).or_insert(q.name.span);
    }
    out
}

/// Binds parameter `p`, written `surface` (its binder `binders`' for that name).
pub(super) fn bind_param(
    bl: &mut BodyLowerer<'_>,
    binders: &HashMap<&str, Span>,
    surface: &str,
    p: &Param,
) {
    let at = binders.get(surface).copied();
    bl.bind_local_as(surface, at, ITy::from_ty(&p.ty), p.name.clone());
}

/// The capabilities a `const` initialiser is lowered with (surface.md §7): the compile-time
/// root's `Alloc` and `Free`, serving its `_` (`ct`), and `Panic`, then every other effect of the
/// run-time root, named after it as the root's are, so that a call needing one elaborates and
/// Core W reports R-Bound at the `const` (R-Comptime clause 1).
fn comptime_caps(env: &Env, span: Span) -> Vec<CapParam> {
    let comptime = crate::prelude::COMPTIME.iter().map(|r| r.effect);
    let rest = crate::prelude::root_effects()
        .filter(|e| crate::prelude::comptime_root(e.name()).is_none());
    comptime
        .chain(rest)
        .map(|e| {
            let name = e.name();
            let args = match e {
                crate::syntax::RootEffect::Throw => vec![Ty::Str],
                _ => env.decls.effect_args(name, Vec::new()),
            };
            CapParam {
                name: name.to_string(),
                effect: name.to_string(),
                region: None,
                bound: Default::default(),
                span,
                binder: None,
                effect_args: args.into_iter().map(|t| (t, span)).collect(),
                reserve: false,
            }
        })
        .collect()
}

/// `[pub] const NAME: T = e;` is Core W's `const` with the initialiser lowered as a body whose
/// result is `T` (so its unsuffixed literals take `T`), under `comptime_caps`. A fact's lifted
/// `const` takes its initialiser's type, an integer's (`S-Type` naming the operand else).
pub(super) fn lower_const_item(
    env: &mut Env,
    out: &mut Output,
    d: &Decl<'_, ast::Const>,
) -> ConstDecl {
    let (core_name, c, span) = (d.cname.as_str(), d.ast, d.span);
    let declared = c.ty.is_some().then(|| {
        let ty = env.decls.const_ty(core_name).expect("declared");
        (ty.clone(), ITy::from_ty(ty))
    });
    let caps = comptime_caps(env, span);
    let reported = env.report.mark();
    let cx = BodyContext {
        item: d.id,
        tparams: &[],
        caps: &caps,
        self_ty: None,
        of: BodyOf::Other,
    };
    let mut bl = BodyLowerer::open(env, cx);
    let ity = match &declared {
        Some((_, ity)) => ity.clone(),
        None => bl.fresh_ty(c.init.span),
    };
    // The initialiser is the tail of a body ending at the item's `;`.
    let semi = Span {
        lo: span.hi.saturating_sub(1),
        ..span
    };
    let init = ast::Block {
        stmts: Vec::new(),
        tail: Some(Box::new(c.init.clone())),
        span: Span {
            lo: c.init.span.lo,
            ..semi
        },
        end: semi,
    };
    let spec = BodySpec {
        ret: &ity,
        method: false,
        tail: false,
        scoped: false,
    };
    let lowered = bl.report_mark();
    let body = bl.lower_body(spec, |_| {}, &init, |_, _| {});
    let failed = !bl.clean_since(lowered);
    let ty = match declared {
        Some((ty, _)) => ty,
        None => match bl.resolved(&ity) {
            ITy::Int => Ty::Int,
            ITy::Fixed(t) => Ty::Fixed(t),
            _ if failed => Ty::Error,
            other => {
                let shown = c.lifted.as_ref().map_or("", |l| &l.shown);
                let msg =
                    format!("`{shown}` is a `{other}`: a fact term's constant part is an integer");
                bl.err(SRule::Type, c.init.span, msg);
                Ty::Error
            }
        },
    };
    bl.close(out);
    match c.lifted.as_ref().map(|l| &l.from) {
        None | Some(ast::LiftedFrom::Check) => {}
        // A name a constant written in place cannot reach is a local or the item's type
        // parameter.
        Some(ast::LiftedFrom::Len) => {
            let hint = "; a length written in place is a constant read at module scope: it may \
                        name `const`s and the module's types, not a local or a type parameter";
            env.report
                .note_since(reported, hint, |e| e.rule == SRule::Name);
        }
        // A name a block's `const` cannot reach is a local or the function's type parameter.
        Some(ast::LiftedFrom::Block) => {
            let hint = "; a `const` in a block is computed at compile time, before the code \
                        around it runs: it may name `const`s, functions and types, not a local \
                        or a type parameter";
            env.report
                .note_since(reported, hint, |e| e.rule == SRule::Name);
        }
        // A name a default cannot reach is another field, or the struct's type parameter.
        Some(ast::LiftedFrom::Default) => {
            let hint = "; a field's default is a `const`, read at module scope: it may name the \
                        `const`s, functions and types of the struct's module, not another field \
                        or a type parameter";
            env.report
                .note_since(reported, hint, |e| e.rule == SRule::Name);
        }
        Some(ast::LiftedFrom::Fact { unreachable }) => {
            let which = |e: &SurfaceError| e.rule == SRule::Name && unreachable.contains(&e.span);
            env.report
                .note_since(reported, super::sigs::FACT_TERM, which);
        }
    }
    ConstDecl {
        public: d.public,
        name: core_name.to_string(),
        ty,
        ty_span: c.ty.as_ref().map_or(c.init.span, |t| t.span),
        caps,
        body,
        span,
        eval: ConstEval::Pending,
    }
}

/// A header's declared `pub fn` (surface.md §11): its signature, with an empty body nothing
/// checks or runs; its callers read its committed entry (R-Interface).
pub(super) fn opaque_fn(env: &Env, prog: &mut Program, t: &FnTask) -> FnDecl {
    let fsig = FnSig::clone(env.decls.fn_sig(t.name).expect("declared"));
    prog.items[t.item.index()] = crate::syntax::ItemNodes {
        exprs: 0,
        blocks: 1,
    };
    let at = t.ast.body.span;
    FnDecl {
        public: fsig.public,
        evaluable: t.ast.evaluable,
        is_unsafe: t.ast.is_unsafe,
        export: fsig.export,
        test: false,
        // Its body is empty and nothing runs it.
        inline: None,
        name: fsig.name,
        caps: fsig.caps,
        params: fsig.params,
        ret: fsig.ret,
        ret_span: fsig.ret_span,
        limit: fsig.limit,
        limit_span: fsig.limit_span,
        requires: fsig.requires,
        ensures: fsig.ensures,
        body: crate::syntax::Block {
            stmts: Vec::new(),
            tail: None,
            span: at,
            end: at,
            id: crate::syntax::BlockId {
                item: t.item,
                local: 0,
            },
        },
        span: fsig.span,
        tparams: fsig.tparams,
    }
}
