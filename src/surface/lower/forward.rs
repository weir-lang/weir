//! `..c`, the last item of a handler (surface.md §3 "Forwarding"): which ops it forwards
//! (`forwards`), and the clause it stands for at each (`clause`).

use super::super::nav::Target;
use super::super::read::ast;
use super::super::{EditFix, SRule, SurfaceError};
use super::env::{Env, Forwarded};
use super::generic::{block, expr, ident, name, param};
use crate::syntax::{CapParam, Kind, OpDecl, OriginPath, Span, Ty};

/// The handler `..c` stands in: its effect with its arguments, and its row's capabilities.
pub struct Site<'a> {
    pub effect: &'a str,
    pub args: &'a [Ty],
    pub caps: &'a [CapParam],
}

/// What handler `h` forwards by its `..c`: each op it writes no clause for and `c` provides.
/// Reports `S-Cap` for a `c` its row has not and `S-Forward` for an op no clause passes on.
pub fn forwards(env: &mut Env, h: &ast::Handler, site: &Site<'_>) -> Forwarded {
    let Some(f) = &h.forward else {
        return Forwarded::default();
    };
    let Some(cap) = capability(env, h, f, site) else {
        return Forwarded::default();
    };
    let target = match cap.binder {
        Some(b) => Target::Local(b),
        None => Target::Item(cap.effect.clone()),
    };
    env.nav.record_use(f.cap.name.span, target);
    let (Some(handled), Some(outer)) = (
        env.decls.effect(site.effect).cloned(),
        env.decls.effect(&cap.effect).cloned(),
    ) else {
        return Forwarded::default();
    };
    let shown = f.cap.to_string();
    let hn = &h.name.name;
    let given = cap.effect_args.iter().map(|(t, _)| t.clone()).collect();
    if cap.effect == site.effect && env.decls.effect_args(&cap.effect, given) != site.args {
        let msg = format!(
            "`..{shown}` forwards to a capability of another instance of `{}` than `{hn}` handles",
            handled.name
        );
        env.err(SRule::Forward, f.span, msg);
        return Forwarded::default();
    }
    // An included op is a copy of its declaration, whose span says it is the same op.
    let provided: Vec<&OpDecl> = (handled.ops.iter())
        .filter(|o| (outer.ops.iter()).any(|p| p.name == o.name && p.span == o.span))
        .collect();
    if provided.is_empty() {
        let msg = format!(
            "`..{shown}` forwards nothing: `{shown}` has no op of the effect `{hn}` handles"
        );
        env.err(SRule::Forward, f.span, msg);
        return Forwarded::default();
    }
    let left: Vec<&OpDecl> = (provided.into_iter())
        .filter(|o| h.clauses.iter().all(|c| c.op.name != o.name))
        .collect();
    if left.is_empty() {
        let msg = format!("`..{shown}` forwards nothing: `{hn}` has a clause for each op; drop it");
        env.err(SRule::Forward, f.span, msg);
        return Forwarded::default();
    }
    for o in &left {
        if let Some(why) = refused(o) {
            let params: Vec<&str> = o.params.iter().map(|p| p.name.as_str()).collect();
            let msg = format!(
                "`..{shown}` cannot forward `{}`: {why}: write its clause, `fn {}({}) {{ … }}`",
                o.name,
                o.name,
                params.join(", ")
            );
            env.err(SRule::Forward, f.span, msg);
        }
    }
    Forwarded {
        cap: cap.name.clone(),
        ops: left.iter().map(|o| o.name.clone()).collect(),
    }
}

/// The capability of `h`'s row that `f` names: by its own name, else by its effect's.
fn capability<'a>(
    env: &mut Env,
    h: &ast::Handler,
    f: &ast::Forward,
    site: &Site<'a>,
) -> Option<&'a CapParam> {
    let n = &f.cap.to_string();
    let at = f.cap.span();
    if let Some(c) = (site.caps.iter()).find(|c| c.binder.is_some() && c.name == *n) {
        return Some(c);
    }
    let Some(effect) = env.resolve_effect_atom_in(at.file, &f.cap) else {
        let msg = format!(
            "no capability `{n}` in the row of `{}`, to forward to",
            h.name.name
        );
        env.err(SRule::Cap, at, msg);
        return None;
    };
    let mut named = site.caps.iter().filter(|c| c.effect == effect);
    if let Some(c) = named.next() {
        if named.next().is_some() {
            let msg = format!(
                "the row of `{}` has two capabilities of `{n}`: forward to one by its name",
                h.name.name
            );
            env.err(SRule::Cap, at, msg);
            return None;
        }
        return Some(c);
    }
    let msg = format!(
        "the row of `{}` has no `{n}` to forward to: write `with {n}` in its declaration",
        h.name.name
    );
    let fix = row_fix(h, n);
    let mut e = SurfaceError::new(SRule::Cap, at, msg);
    e.fix = fix.map(Box::new);
    env.report.push(e);
    None
}

/// The fix that adds `atom` to the row of handler `h`; none where its place is after what the
/// tree keeps no end of, the effect's type arguments.
pub fn row_fix(h: &ast::Handler, atom: &str) -> Option<EditFix> {
    let (after, text) = match h.row.last() {
        Some(a) => (a.span, format!(", {atom}")),
        None => {
            let at = (h.answer.as_ref().map(|t| t.span))
                .or(h.serves.as_ref().map(|c| c.span))
                .or(h.effect_args.is_empty().then_some(h.effect.name.span))?;
            (at, format!(" with {atom}"))
        }
    };
    let at = Span {
        lo: after.hi,
        ..after
    };
    let title = format!("add `{atom}` to the row of `{}`", h.name.name);
    Some(EditFix::one(title, true, at, text))
}

/// Why no clause passes `op` on, whatever the handler outside.
fn refused(op: &OpDecl) -> Option<String> {
    for p in &op.params {
        if p.held {
            return Some(format!(
                "its parameter `{}` is a `held` task, which a clause starts in a `Group` of its handler's own (core.md R-Held)",
                p.name
            ));
        }
        if matches!(p.ty, Ty::Fn(_)) {
            return Some(format!(
                "its parameter `{}` is a callback, which a clause may call and not hand on (core.md R-NoReentry)",
                p.name
            ));
        }
        if op.kind == Kind::Raise && borrows_caller(&p.ty) {
            return Some(format!(
                "its parameter `{}` borrows from the caller, which a `raise` unwinds before the clause runs (core.md R-Escape)",
                p.name
            ));
        }
    }
    let of_self = |o: &OriginPath| o.path.first().is_some_and(|r| r == "self");
    if (op.ret.declared_origins()).is_some_and(|from| from.iter().any(of_self)) {
        return Some("its result borrows the state of the handler that answers it, and a clause lends only its own handler's (core.md R-HandOut)".to_string());
    }
    None
}

/// Whether a value of type `t` holds a borrow of what its maker owns, not one of static storage.
fn borrows_caller(t: &Ty) -> bool {
    match t {
        Ty::Borrow(_, t, from) => {
            let lasts = |o: &OriginPath| o.path.first().is_some_and(|r| r == "static");
            !(from.as_ref()).is_some_and(|from| from.iter().all(lasts)) || borrows_caller(t)
        }
        Ty::Named(_, _, args) => args.iter().any(borrows_caller),
        _ => false,
    }
}

/// The clause `f` stands for at `op`: `c.op(__f0, …)`, answering as a clause without `cont` does.
pub fn clause(f: &ast::Forward, cap: &str, op: &OpDecl) -> ast::Clause {
    let at = f.span;
    // No identifier the program writes: an empty span records no use.
    let nowhere = Span { lo: at.hi, ..at };
    let params: Vec<String> = (0..op.params.len()).map(|i| format!("__f{i}")).collect();
    let call = expr(
        ast::ExprKind::MethodCall {
            recv: Box::new(name(cap, nowhere)),
            method: ident(&op.name, nowhere),
            targs: None,
            args: params.iter().map(|p| name(p, at)).collect(),
        },
        at,
    );
    ast::Clause {
        kind: None,
        inline: None,
        op: ident(&op.name, nowhere),
        tparams: Vec::new(),
        params: params.iter().map(|p| param(p, at)).collect(),
        ret: None,
        cont: None,
        body: block(Vec::new(), call, at),
        span: at,
    }
}
