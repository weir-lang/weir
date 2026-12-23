//! Effect-generic handlers (surface.md §3, research/durable.md §3.1): `handler H<E: effect>`
//! with one clause `_` elaborates to one generic function checked once, `H__each`, whose row is
//! the handler's with `E`'s atom a capability of `std::effect`'s `Forward<A, R>`; and each
//! `H::<X>` the program installs to a handler `H__X` of `X` plus, per op `o` of `X`, a handler
//! `H__X__o` of `Forward` that performs `o` on the next `X` out. The glue is written here as
//! surface clauses and lowered as any handler's are, so capabilities, types and drops are
//! resolved as for the program's own code; every node of it is at the `H::<X>` it serves.

use std::collections::HashMap;
use std::sync::Arc;

use super::super::{SRule, read::ast};
use super::env::{
    Env, FnSig, GeneratedItem, HandlerAnswer, HandlerSig, Instance, Template, subst_for,
};
use super::ty::{TUPLES, TpNames, TyScope, lower_ty};
use crate::syntax::{CapParam, HandlerAttrs, IntTy, Kind, OpDecl, Recv, Span, Ty};

/// The most parameters an op of an instance may have: its arguments reach the clause as one
/// value, a tuple of at most six components when there are two or more (surface.md §4).
const MAX_PARAMS: usize = 6;

/// The Core W names of `std::effect`'s `Op` and `Forward`, which the glue and the generic
/// function's row name whatever the program's own items are called (decision 5030).
pub const OP: &str = "Op__std__effect";
pub const FORWARD: &str = "Forward__std__effect";

/// Whether row atom `a` names effect parameter `e`.
pub fn names_param(a: &ast::RowAtom, e: &ast::Ident) -> bool {
    a.atom.module.is_empty()
        && a.atom.name.name == e.name
        && a.targs.is_empty()
        && a.region.is_none()
}

/// The generic clause `_` of template `h`, when it has one.
pub fn generic_clause(h: &ast::Handler) -> Option<&ast::Clause> {
    h.clauses.iter().find(|c| c.op.name == "_")
}

/// The function a template's clause `_` elaborates to, as a surface function named as the
/// handler: the clause's type parameters, parameters, result and body, under the handler's row
/// without `E`'s atom, whose `Forward` capability `forward_cap` adds once the row is lowered.
/// `None` for a handler that is no template or has no clause `_`.
pub fn each_fn(h: &ast::Handler) -> Option<ast::Fn> {
    let e = h.effect_param.as_deref()?;
    let cl = generic_clause(h)?;
    Some(ast::Fn {
        evaluable: crate::syntax::Evaluable::Implied,
        name: h.name.clone(),
        tparams: cl.tparams.clone(),
        recv: None,
        params: cl.params.clone(),
        ret: cl.ret.clone(),
        ret_ends_fn: false,
        limit: None,
        row: (h.row.iter())
            .filter(|a| !names_param(a, e))
            .cloned()
            .collect(),
        requires: Vec::new(),
        ensures: Vec::new(),
        wheres: Vec::new(),
        body: cl.body.clone(),
        inline: cl.inline,
    })
}

/// The capability `E`'s atom `a` is in the generic function's row: `name: Forward<A, R>` with
/// the atom's bound, and `Forward`'s default when the atom writes no policy attribute, as a
/// function's bare atom takes its effect's (surface.md §3).
pub fn forward_cap(env: &Env, a: &ast::RowAtom, name: String, args: [(Ty, Span); 2]) -> CapParam {
    let mut bound = a.bound.clone();
    if !ast::writes_policy(&bound)
        && let Some(d) = env.decls.effect_default(FORWARD)
    {
        bound.attrs.extend_from_slice(&d.attrs);
        bound.opt_in.clone_from(&d.opt_in);
    }
    CapParam {
        name,
        effect: FORWARD.to_string(),
        region: None,
        bound,
        span: a.span,
        binder: a.name.as_ref().map(|n| n.span),
        effect_args: args.to_vec(),
        reserve: false,
    }
}

/// Whether the generic function's lowered first parameter type `ty` is `std::effect::Op`, else
/// reports it at `at` (the clause's written type; any `Op` of the program's own is another item).
pub fn check_op_param(env: &mut Env, ty: &Ty, at: Span) -> bool {
    let ok = matches!(ty, Ty::Named(n, _, a) if n == OP && a.is_empty());
    if !ok {
        let msg = "the first parameter of clause `_` is the op it handles, a `std::effect::Op` \
                   (`use std::effect::{Op};` brings it in)";
        env.err(SRule::EffectGeneric, at, msg);
    }
    ok
}

/// Reports each restriction effect-generic handler `h` breaks (`S-EffectGeneric`, surface.md
/// §3): whether it keeps them all. A `_` clause of a handler that is no template is reported too.
pub fn check_template(env: &mut Env, h: &ast::Handler) -> bool {
    let before = env.report.mark();
    let hn = &h.name.name;
    let Some(e) = h.effect_param.as_deref() else {
        for c in h.clauses.iter().filter(|c| c.op.name == "_") {
            let msg = format!(
                "`{hn}` has a generic clause `_`, which only an effect-generic handler has \
                 (`handler {hn}<E: effect> for E`)"
            );
            env.err(SRule::EffectGeneric, c.op.span, msg);
        }
        return env.report.clean_since(before);
    };
    let en = &e.name;
    let err = |env: &mut Env, at: Span, msg: String| env.err(SRule::EffectGeneric, at, msg);
    if let Some(tp) = h.tparams.first() {
        let msg = format!("effect-generic handler `{hn}` takes no parameter but its effect `{en}`");
        err(env, tp.span, msg);
    }
    let foreign = (h.attrs.iter())
        .find(|(a, _)| matches!(a, ast::HandlerAttr::Link | ast::HandlerAttr::Model));
    if let Some((a, at)) = foreign {
        let role = if *a == ast::HandlerAttr::Link {
            "link"
        } else {
            "model"
        };
        let msg = format!(
            "effect-generic handler `{hn}` is no `{role}` handler: the root supplies a foreign effect one handler of that effect"
        );
        err(env, *at, msg);
    }
    let for_e = h.effect.module.is_empty() && h.effect.name.name == *en && h.effect_args.is_empty();
    if !for_e {
        let msg =
            format!("effect-generic handler `{hn}` handles its effect parameter: write `for {en}`");
        err(env, h.effect.span(), msg);
    }
    let atoms: Vec<&ast::RowAtom> = h.row.iter().filter(|a| names_param(a, e)).collect();
    match atoms[..] {
        [] => {
            let msg = format!(
                "`{en}` is missing from the row of `{hn}`: its clause performs each op it \
                 intercepts on the next `{en}` out (write `with {en}, …`)"
            );
            err(env, h.name.span, msg);
        }
        [a] if !a.bound.kinds.is_empty() => {
            let msg = format!(
                "the atom of effect parameter `{en}` names no op kinds: `{en}` is any effect"
            );
            err(env, a.span, msg);
        }
        [_] => {}
        [_, b, ..] => {
            let msg = format!("`{en}` is named twice in the row of `{hn}`");
            err(env, b.span, msg);
        }
    }
    let no = |what: &str, why: &str| format!("effect-generic handler `{hn}` has no {what}: {why}");
    let state_why = "state belongs to a handler of an effect its clause performs";
    if let Some(f) = h.fields.first() {
        err(env, f.span, no("state", state_why));
    }
    if let Some(f) = &h.finally {
        err(env, f.span, no("`finally`", state_why));
    }
    if let Some(t) = &h.answer {
        let why = "the answer of each op is the clause's result `R`";
        err(env, t.span, no("answer type `-> T`", why));
    }
    if let Some(c) = &h.serves {
        err(
            env,
            c.span,
            no("served region `in c`", "it handles no `Alloc`"),
        );
    }
    let one = format!(
        "effect-generic handler `{hn}` has one clause, `fn _<A, R>(op: Op, args: A) -> R`, for \
         every op of `{en}`"
    );
    let mut generic = h.clauses.iter().filter(|c| c.op.name == "_");
    match generic.next() {
        None => err(env, h.name.span, one.clone()),
        Some(cl) => check_clause(env, cl),
    }
    for c in generic {
        err(env, c.op.span, format!("{one}; this is a second"));
    }
    for c in h.clauses.iter().filter(|c| c.op.name != "_") {
        let msg = format!("{one}; `{}` is a clause for one op", c.op.name);
        err(env, c.op.span, msg);
    }
    env.report.clean_since(before)
}

/// Reports what generic clause `cl` writes that it may not: a kind, a continuation, or a
/// signature other than `(op: Op, args: A) -> R` over two of its own type parameters (whose
/// `Op` is `std::effect`'s, `check_op_param`).
fn check_clause(env: &mut Env, cl: &ast::Clause) {
    if let Some((k, at)) = cl.kind {
        let msg = format!(
            "clause `_` takes the kind of each op it handles, so it writes none (not `{k}`)"
        );
        env.err(SRule::EffectGeneric, at, msg);
    }
    if let Some(k) = &cl.cont {
        let msg = "clause `_` binds no continuation: it answers each op by returning";
        env.err(SRule::EffectGeneric, k.span, msg);
    }
    let tps = TpNames::of_ast(&cl.tparams);
    let named = |t: &ast::Ty| match &t.kind {
        ast::TyKind::Named {
            path,
            args,
            region: None,
        } if args.is_empty() => match path.as_slice() {
            [n] => Some(n.name.clone()),
            _ => None,
        },
        _ => None,
    };
    let tparam = |t: &ast::Ty| named(t).filter(|n| tps.contains(n));
    let op_ok = (cl.params.first()).and_then(|p| p.ty.as_ref()).is_some_and(
        |t| matches!(&t.kind, ast::TyKind::Named { args, region: None, .. } if args.is_empty()),
    );
    let a = (cl.params.get(1))
        .and_then(|p| p.ty.as_ref())
        .and_then(tparam);
    let r = cl.ret.as_ref().and_then(tparam);
    let plain = cl.params.iter().all(|p| !p.out);
    if cl.params.len() != 2 || !op_ok || a.is_none() || r.is_none() || a == r || !plain {
        let msg = "clause `_` is `fn _<A, R>(op: Op, args: A) -> R`, `A` and `R` two of its own \
                   type parameters: the op, its arguments and its result";
        env.err(SRule::EffectGeneric, cl.op.span, msg);
    }
}

/// What a `with H::<X>` installs (`plan`): an instance the program has already, or a new one,
/// which `register` adds once the `with` has checked each op's `bounds`.
pub enum Plan {
    Known(String),
    New(NewInstance),
}

/// An instance `H::<X>` not yet generated.
pub struct NewInstance {
    key: (String, String, Vec<Ty>),
    template: Arc<Template>,
    effect: String,
    effect_name: String,
    args: Vec<Ty>,
    /// `H::<X>` for messages.
    shown: String,
    at: Span,
    /// Each trait bound the generic clause puts on its `A` or `R`, at each op's type.
    pub bounds: Vec<OpBound>,
}

/// Op `op`'s argument or result type `ty`, which the generic clause's parameter `param` is at
/// the op and which bound `trait_` must serve: `want` its arguments, `ty` first.
pub struct OpBound {
    pub op: String,
    pub param: String,
    pub ty: Ty,
    pub trait_: String,
    pub want: Vec<Ty>,
}

impl NewInstance {
    /// `S-EffectGeneric` at the `with`: `b`'s type has no impl of the trait the clause bounds
    /// its parameter by.
    pub fn unmet(&self, env: &mut Env, b: &OpBound) {
        let tr =
            (env.decls.trait_sig(&b.trait_)).map_or(b.trait_.clone(), |t| t.surface_name.clone());
        let what = match b.want.len() {
            1 => format!("`{}`", b.ty),
            _ => {
                let rest: Vec<String> = b.want[1..].iter().map(Ty::to_string).collect();
                format!("`{}` at `{tr}<{}>`", b.ty, rest.join(", "))
            }
        };
        let msg = format!(
            "`{}::<{}>` cannot handle op `{}`: the generic clause bounds `{}` by `{tr}`, and {what} \
             has no impl of it",
            self.template.surface, self.shown, b.op, b.param
        );
        env.err(SRule::EffectGeneric, self.at, msg);
    }
}

/// What `with H::<X>` installs, written at `at` (`H` the Core W name of a template, `targs` the
/// written `<X>`, in a body over type parameters `tparams`): the instance the program has, or a
/// new one, first installed here. `None`, with an `S-EffectGeneric` error, when `X` is no effect
/// or has an op no generic clause can handle; also, silently, when the template's own
/// declaration was reported.
pub fn plan(
    env: &mut Env,
    h: &str,
    targs: Option<&[ast::Ty]>,
    tparams: &TpNames,
    at: Span,
) -> Option<Plan> {
    let t = env.decls.template(h)?.clone();
    if !t.valid {
        return None;
    }
    let hn = t.surface.clone();
    let Some([x]) = targs else {
        let msg = format!(
            "`{hn}` is effect-generic: install it for one effect, `with {hn}::<E> {{ … }}`"
        );
        env.err(SRule::EffectGeneric, at, msg);
        return None;
    };
    let not_effect = |env: &mut Env, what: &str| {
        let msg = format!("{what} is not an effect: `{hn}::<E>` installs `{hn}` for an effect `E`");
        env.err(SRule::EffectGeneric, x.span, msg);
    };
    let ast::TyKind::Named {
        path,
        args: written,
        region: None,
    } = &x.kind
    else {
        not_effect(env, "this type");
        return None;
    };
    let (last, module) = path.split_last().expect("a path has a segment");
    let q = ast::QualName {
        module: module.to_vec(),
        name: last.clone(),
    };
    let effect = (env.resolve_effect_atom_in(x.span.file, &q)).filter(|e| !env.decls.is_trait(e));
    let Some(effect) = effect else {
        not_effect(env, &format!("`{q}`"));
        return None;
    };
    let written: Vec<Ty> = (written.iter())
        .map(|a| lower_ty(env, a, TyScope::new(tparams)))
        .collect();
    let open = |t: &Ty| (tparams.iter()).any(|p| t.subst_ty(&[(p.as_str(), Ty::Error)]) != *t);
    if written.iter().any(open) {
        let msg = format!(
            "`{hn}::<{q}<…>>` installs one handler for the whole program: `{q}`'s type \
             arguments are concrete types, not type parameters"
        );
        env.err(SRule::EffectGeneric, x.span, msg);
        return None;
    }
    let args = env.decls.effect_args(&effect, written);
    let key = (h.to_string(), effect.clone(), args.clone());
    if let Some(name) = env.decls.instance(&key) {
        return Some(Plan::Known(name.to_string()));
    }
    let ed = env.decls.effect(&effect)?.clone();
    let sub = subst_for(&ed.tparams, &args);
    let shown = match args.is_empty() {
        true => q.to_string(),
        false => {
            let args: Vec<String> = args.iter().map(Ty::to_string).collect();
            format!("{q}<{}>", args.join(", "))
        }
    };
    let mut ok = true;
    for op in &ed.ops {
        for why in unhandled(op) {
            let msg = format!("`{hn}::<{shown}>` cannot handle op `{}`: {why}", op.name);
            env.err(SRule::EffectGeneric, at, msg);
            ok = false;
        }
    }
    // A refusal is reported at each `with`, never remembered: a lowering that is undone (a
    // `match` peeking its scrutinee) undoes its reports, and the next must make them again.
    if !ok {
        return None;
    }
    let bounds = match env.decls.fn_sig(&t.each) {
        Some(sig) => op_bounds(env, sig, &ed.ops, &sub),
        None => Vec::new(),
    };
    Some(Plan::New(NewInstance {
        key,
        template: t,
        effect,
        effect_name: q.name.name.clone(),
        args,
        shown,
        at,
        bounds,
    }))
}

/// The type an op's arguments reach the generic clause as, and its result, under `sub`: no
/// parameter is `Unit`, one its type, more a tuple of theirs (surface.md §3).
fn op_types(op: &OpDecl, sub: &[(String, Ty)]) -> (Ty, Ty) {
    let params: Vec<Ty> = op.params.iter().map(|p| p.ty.subst_ty(sub)).collect();
    let a = match params.len() {
        0 => Ty::Unit,
        1 => params.into_iter().next().expect("one parameter"),
        n => Ty::Named(TUPLES[n - 2].into(), None, params),
    };
    (a, op.ret.subst_ty(sub))
}

/// Each trait bound generic function `sig` puts on its arguments' or result's type parameter,
/// at each of `ops`' types: a type parameter's `canon` bound or a trait capability of it.
fn op_bounds(env: &Env, sig: &FnSig, ops: &[OpDecl], sub: &[(String, Ty)]) -> Vec<OpBound> {
    let (Some(Ty::Param(a)), Ty::Param(r)) = (sig.params.get(1).map(|p| &p.ty), &sig.ret) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for op in ops {
        let (a_o, r_o) = op_types(op, sub);
        let at: [(&str, Ty); 2] = [(a, a_o.clone()), (r, r_o.clone())];
        let of = |p: &str| {
            (p == a)
                .then(|| a_o.clone())
                .or_else(|| (p == r).then(|| r_o.clone()))
        };
        let mut push = |param: &str, trait_: &str, rest: &[(Ty, Span)]| {
            let Some(ty) = of(param) else { return };
            let mut want = vec![ty.clone()];
            want.extend(rest.iter().map(|(t, _)| t.subst_ty(&at)));
            out.push(OpBound {
                op: op.name.clone(),
                param: param.to_string(),
                ty,
                trait_: trait_.to_string(),
                want,
            });
        };
        for tp in &sig.tparams {
            for b in &tp.bound.canon {
                push(&tp.name, &b.effect, &b.args);
            }
        }
        for c in sig.caps.iter().filter(|c| env.decls.is_trait(&c.effect)) {
            if let Some((Ty::Param(p), _)) = c.effect_args.first() {
                push(p, &c.effect, &c.effect_args[1..]);
            }
        }
    }
    out
}

/// Generates instance `n` when `ok` (its bounds hold at the `with`): its handler of `X` and a
/// forwarding handler per op, their signatures registered now and their clauses lowered once
/// every body is (`emit_instances`, from `pending`). Its handler's Core W name; `None` when
/// not `ok`, which `plan`'s refusals are not remembered for either.
pub fn register(
    env: &mut Env,
    n: NewInstance,
    ok: bool,
    pending: &mut Vec<Instance>,
) -> Option<String> {
    if !ok {
        return None;
    }
    let NewInstance {
        key,
        template: t,
        effect,
        effect_name,
        args,
        at,
        ..
    } = n;
    let h = key.0.clone();
    let ed = env.decls.effect(&effect)?.clone();
    let sub = subst_for(&ed.tparams, &args);
    let name = fresh_item_name(env, format!("{h}__{effect}"));
    let x_cap = CapParam {
        name: t.cap.clone(),
        effect: effect.clone(),
        region: None,
        bound: t.bound.clone(),
        span: at,
        binder: None,
        effect_args: args.iter().map(|a| (a.clone(), at)).collect(),
        reserve: false,
    };
    let sig =
        |name: &str, caps: Vec<CapParam>, effect: &str, args: Vec<Ty>, kinds, attrs| HandlerSig {
            name: name.to_string(),
            tparams: Vec::new(),
            caps,
            fields: Vec::new(),
            effect: effect.to_string(),
            effect_args: args.into_iter().map(|a| (a, at)).collect(),
            attrs,
            foreign: None,
            finally_cap: None,
            span: at,
            clause_kinds: kinds,
            answer: HandlerAnswer::Open,
        };
    // A forwarding handler has no state, so it is `shared` whatever the template is: a bare
    // `Forward` atom asks for a `portable` capability (its default).
    let fwd_attrs = HandlerAttrs {
        recv: Recv::Shared,
        ..t.attrs.clone()
    };
    let mut forwards = Vec::new();
    for op in &ed.ops {
        let fwd = fresh_item_name(env, format!("{name}__{}", op.name));
        let (a, r) = op_types(op, &sub);
        let kinds = HashMap::from([("forward".to_string(), op.kind)]);
        let fa = vec![a, r];
        let s = sig(
            &fwd,
            vec![x_cap.clone()],
            FORWARD,
            fa,
            kinds,
            fwd_attrs.clone(),
        );
        env.decls.declare_handler(fwd.clone(), Arc::new(s));
        env.records.generated_item(GeneratedItem {
            core: fwd.clone(),
            template: h.clone(),
            of: Some((effect.clone(), args.clone(), Some(op.name.clone()))),
        });
        forwards.push(fwd);
    }
    let mut caps = t.caps.clone();
    caps.insert(t.at.min(caps.len()), x_cap);
    let kinds = (ed.ops.iter()).map(|o| (o.name.clone(), o.kind)).collect();
    let s = sig(&name, caps, &effect, args.clone(), kinds, t.attrs.clone());
    env.decls.declare_handler(name.clone(), Arc::new(s));
    env.records.generated_item(GeneratedItem {
        core: name.clone(),
        template: h,
        of: Some((effect.clone(), args, None)),
    });
    pending.push(Instance {
        name: name.clone(),
        template: t,
        effect,
        effect_name,
        forwards,
        at,
    });
    env.decls.declare_instance_name(key, name.clone());
    Some(name)
}

/// Why no generic clause can handle `op` (surface.md §3): a kind with no answer to give or an
/// abort that cannot cross the `once` forward; arguments that are no owned values; too many.
fn unhandled(op: &OpDecl) -> Vec<String> {
    let mut out = Vec::new();
    match op.kind {
        Kind::Fallible => out.push(
            "it is `fallible`, and its abort cannot cross the `once` forward to the next handler"
                .to_string(),
        ),
        k @ (Kind::Raise | Kind::Terminal) => out.push(format!(
            "it is `{k}`, which never answers, so the generic clause has no result to give"
        )),
        Kind::Tail | Kind::Linear | Kind::Once => {}
    }
    if !op.ensures.is_empty() {
        out.push(
            "it declares `ensures`, which the generic clause's forwarded answer cannot establish \
             (core.md R-EnsureFact clause 7): install a handler written for the effect"
                .to_string(),
        );
    }
    if op.params.len() > MAX_PARAMS {
        out.push(format!(
            "it has {} parameters, and its arguments reach the clause as one tuple of at most \
             {MAX_PARAMS}",
            op.params.len()
        ));
    }
    for p in &op.params {
        let what = match () {
            () if p.held => "is `held`",
            () if p.keep => "is `keep`",
            () if matches!(p.ty, Ty::Borrow(..)) => "is a borrow",
            () => continue,
        };
        out.push(format!(
            "its parameter `{}` {what}, and the generic clause takes owned arguments",
            p.name
        ));
    }
    out
}

/// `base`, or `base__2`, `base__3`, … : the first no item has, claimed.
fn fresh_item_name(env: &mut Env, base: String) -> String {
    let mut name = base.clone();
    let mut n = 1;
    while !env.scope.claim_item_name(&name) {
        n += 1;
        name = format!("{base}__{n}");
    }
    name
}

/// The surface handlers instance `inst` lowers to, forwarding handlers first: each op's
/// `H__X__o`, whose clause `forward(args)` performs the op on the instance's capability of `X`,
/// and `H__X`, whose clause for op `o` installs `H__X__o` and calls the generic function with
/// `o`'s `Op` and arguments. Each clause is written at its op's kind: a `tail` one is its body,
/// a `linear` one resumes with it, a `once` one resumes with it and cancels on an abort.
pub fn glue(env: &Env, inst: &Instance) -> Vec<(String, ast::Handler)> {
    let at = inst.at;
    let ops: Vec<OpDecl> = env
        .decls
        .effect(&inst.effect)
        .map_or_else(Vec::new, |ed| ed.ops.clone());
    let mut out = Vec::new();
    let mut clauses = Vec::new();
    for (i, (op, fwd)) in ops.iter().zip(&inst.forwards).enumerate() {
        let n = op.params.len();
        let parts: Vec<String> = (0..n).map(|j| format!("__gb{j}")).collect();
        let perform = expr(
            ast::ExprKind::MethodCall {
                recv: Box::new(name(&inst.template.cap, at)),
                method: ident(&op.name, at),
                targs: None,
                args: match n {
                    0 => Vec::new(),
                    1 => vec![name(ARGS, at)],
                    _ => parts.iter().map(|p| name(p, at)).collect(),
                },
            },
            at,
        );
        let value = match n {
            0 | 1 => perform,
            _ => {
                let pattern = ast::Pattern::Tuple(
                    parts
                        .iter()
                        .map(|p| ast::Pattern::Binder(ident(p, at)))
                        .collect(),
                    at,
                );
                let split = ast::Stmt::LetPat {
                    pattern,
                    ty: None,
                    init: name(ARGS, at),
                    els: None,
                    span: at,
                };
                expr(ast::ExprKind::Block(block(vec![split], perform, at)), at)
            }
        };
        let fwd_clause = clause(op.kind, "forward", vec![param(ARGS, at)], value, at);
        out.push((fwd.clone(), handler(fwd, vec![fwd_clause], at)));

        let params: Vec<String> = (0..n).map(|j| format!("__ga{j}")).collect();
        let args = match n {
            0 => expr(ast::ExprKind::Unit, at),
            1 => name(&params[0], at),
            _ => expr(
                ast::ExprKind::Tuple(params.iter().map(|p| name(p, at)).collect()),
                at,
            ),
        };
        let field = |f: &str, value: ast::ExprKind| ast::FieldInit {
            name: ident(f, at),
            value: expr(value, at),
        };
        let op_lit = expr(
            ast::ExprKind::StructLit {
                path: vec![ident(OP, at)],
                targs: None,
                init: ast::FieldInits {
                    fields: vec![
                        field("effect", ast::ExprKind::Str(inst.effect_name.clone())),
                        field("name", ast::ExprKind::Str(op.name.clone())),
                        field("index", ast::ExprKind::Int(i as u64, Some(IntTy::Usize))),
                    ],
                    base: None,
                },
            },
            at,
        );
        let call = expr(
            ast::ExprKind::Call {
                callee: Box::new(name(&inst.template.each, at)),
                targs: None,
                caps: None,
                args: vec![op_lit, args],
            },
            at,
        );
        let with = expr(
            ast::ExprKind::With {
                binder: None,
                target: vec![ident(fwd, at)],
                targs: None,
                caps: None,
                args: None,
                body: block(Vec::new(), call, at),
            },
            at,
        );
        let params = params.iter().map(|p| param(p, at)).collect();
        clauses.push(clause(op.kind, &op.name, params, with, at));
    }
    out.push((inst.name.clone(), handler(&inst.name, clauses, at)));
    out
}

/// The parameter of a forwarding clause: the op's arguments as one value.
const ARGS: &str = "__gargs";

/// A clause for op `op` of kind `kind` answering `value`: `tail` returns it, `linear` resumes
/// with it, `once` binds it, cancelling the continuation on an abort, then resumes with it.
fn clause(
    kind: Kind,
    op: &str,
    params: Vec<ast::Param>,
    value: ast::Expr,
    at: Span,
) -> ast::Clause {
    let k = ident("__gk", at);
    let resume = |v| expr(ast::ExprKind::Resume(k.clone(), Box::new(v)), at);
    let (cont, body) = match kind {
        Kind::Linear => (Some(k.clone()), block(Vec::new(), resume(value), at)),
        Kind::Once => {
            let cancel = ast::Stmt::Expr(expr(ast::ExprKind::Cancel(k.clone()), at));
            let guard = ast::Guard::Block(ast::Block {
                stmts: vec![cancel],
                tail: None,
                span: at,
                end: at,
            });
            let r = ast::Stmt::Let {
                name: ident("__gr", at),
                ty: None,
                init: expr(ast::ExprKind::OnAbort(Box::new(value), guard), at),
                span: at,
            };
            (
                Some(k.clone()),
                block(vec![r], resume(name("__gr", at)), at),
            )
        }
        _ => (None, block(Vec::new(), value, at)),
    };
    ast::Clause {
        kind: Some((kind, at)),
        // The clause calls the generic clause's function, which holds its hint (`each_fn`).
        inline: None,
        op: ident(op, at),
        tparams: Vec::new(),
        params,
        ret: None,
        cont,
        body,
        span: at,
    }
}

fn handler(name: &str, clauses: Vec<ast::Clause>, at: Span) -> ast::Handler {
    ast::Handler {
        name: ident(name, at),
        tparams: Vec::new(),
        effect_param: None,
        fields: Vec::new(),
        effect: ast::QualName::bare(ident(name, at)),
        effect_args: Vec::new(),
        serves: None,
        answer: None,
        within: None,
        row: Vec::new(),
        attrs: Vec::new(),
        attr_at: ast::AttrAt::After(at),
        clauses,
        finally: None,
    }
}

fn ident(name: &str, at: Span) -> ast::Ident {
    ast::Ident {
        name: name.to_string(),
        span: at,
    }
}

fn expr(kind: ast::ExprKind, at: Span) -> ast::Expr {
    ast::Expr { kind, span: at }
}

fn name(n: &str, at: Span) -> ast::Expr {
    expr(ast::ExprKind::Name(ident(n, at)), at)
}

fn block(stmts: Vec<ast::Stmt>, tail: ast::Expr, at: Span) -> ast::Block {
    ast::Block {
        stmts,
        tail: Some(Box::new(tail)),
        span: at,
        end: at,
    }
}

fn param(n: &str, at: Span) -> ast::Param {
    ast::Param {
        name: ident(n, at),
        ty: None,
        out: false,
        mutable: false,
        public: false,
        default: None,
        span: at,
    }
}
