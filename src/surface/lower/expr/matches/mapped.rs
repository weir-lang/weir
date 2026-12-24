//! `S-ManualMap` (surface.md §12): an `if let` or `match` on an `Option` that writes out
//! `Option::map`. `candidate` notes the form where it is lowered, and `judge_maps` keeps the
//! ones whose body a closure may hold, once inference has settled the body around it: what it
//! is unsure of it leaves unreported.

use std::collections::HashSet;

use super::super::BodyLowerer;
use crate::check::{free_names_of, walk_block};
use crate::surface::lower::closure;
use crate::surface::lower::items::may_borrow;
use crate::surface::lower::ity::ITy;
use crate::surface::lower::unused::{MapBody, MapHead, Unused};
use crate::surface::read::ast;
use crate::syntax::{Block, Builtin, Child, Expr, ExprId, ExprKind, MatchMode, Span, Ty};

/// The call `Some(e)` that `body`, or the block it is, ends with, and whether statements come
/// before it.
fn some_of(body: &ast::Expr) -> Option<(&ast::Expr, bool)> {
    let (end, stmts) = match &body.kind {
        ast::ExprKind::Block(b) => (b.tail.as_deref()?, !b.stmts.is_empty()),
        _ => (body, false),
    };
    match &end.kind {
        ast::ExprKind::Call {
            callee,
            targs: None,
            caps: None,
            args,
        } if args.len() == 1 && named(callee, "Some") => Some((end, stmts)),
        _ => None,
    }
}

fn named(e: &ast::Expr, name: &str) -> bool {
    matches!(&e.kind, ast::ExprKind::Name(x) if x.name == name)
}

/// Whether `body` answers `None` and does nothing else.
fn is_none(body: &ast::Expr) -> bool {
    match &body.kind {
        ast::ExprKind::Block(b) => {
            b.stmts.is_empty() && b.tail.as_deref().is_some_and(|t| named(t, "None"))
        }
        _ => named(body, "None"),
    }
}

/// Whether `p` matches every value of its type as a closure's parameter does; `wild` is set
/// where it leaves a part unnamed.
fn is_param(p: &ast::Pattern, wild: &mut bool) -> bool {
    match p {
        ast::Pattern::Binder(_) => true,
        ast::Pattern::Wildcard(_) => {
            *wild = true;
            true
        }
        ast::Pattern::Ref(p, _) => matches!(**p, ast::Pattern::Binder(_)),
        ast::Pattern::Tuple(ps, _) => ps.iter().all(|p| is_param(p, wild)),
        _ => false,
    }
}

/// A `match` or `if let` with the form of a `map`, and whether its pattern leaves a part of the
/// payload unnamed, which only a `copy` one may in a closure's stead.
#[derive(Clone)]
pub(in crate::surface::lower::expr) struct Candidate {
    warning: Unused,
    wild: bool,
}

impl BodyLowerer<'_> {
    pub(super) fn candidate(
        &self,
        scrutinee: &ast::Expr,
        arms: &[ast::Arm],
        form: ast::MatchForm,
        span: Span,
    ) -> Option<Candidate> {
        let closes = self.fn_row.as_ref().is_some_and(|r| r.closes);
        if !closes || !self.reflect_binders.is_empty() || !self.env.uses.judged(span.file) {
            return None;
        }
        let [a, b] = arms else {
            return None;
        };
        let (some, none) = match &a.pattern {
            ast::Pattern::Variant { args: Some(_), .. } => (a, b),
            _ if form == ast::MatchForm::Match => (b, a),
            _ => return None,
        };
        let ast::Pattern::Variant {
            path,
            args: Some(args),
            ..
        } = &some.pattern
        else {
            return None;
        };
        let ([variant], [param]) = (&path[..], &args[..]) else {
            return None;
        };
        let other = match &none.pattern {
            ast::Pattern::Wildcard(_) => std::ptr::eq(none, b),
            ast::Pattern::Binder(x) => x.name == "None",
            ast::Pattern::Variant { path, args, .. } => {
                args.is_none() && path.last().is_some_and(|x| x.name == "None")
            }
            _ => false,
        };
        let mut wild = false;
        if variant.name != "Some"
            || !other
            || some.guard.is_some()
            || none.guard.is_some()
            || !is_none(&none.body)
            || !is_param(param, &mut wild)
        {
            return None;
        }
        let (call, stmts) = some_of(&some.body)?;
        // `Some(x) => Some(x)` is the scrutinee itself, no `map`.
        if let (ast::ExprKind::Call { args, .. }, ast::Pattern::Binder(x)) = (&call.kind, param)
            && !stmts
            && named(&args[0], &x.name)
        {
            return None;
        }
        let head = match form {
            ast::MatchForm::IfLet => MapHead::IfLet(Span {
                lo: a.pattern.span().hi,
                hi: a.body.span.lo,
                ..span
            }),
            ast::MatchForm::Match => MapHead::Match(Span {
                hi: a.span.lo,
                ..span
            }),
            ast::MatchForm::Let | ast::MatchForm::LetElse | ast::MatchForm::Is => return None,
        };
        let chains = matches!(
            scrutinee.kind,
            ast::ExprKind::Name(_)
                | ast::ExprKind::Path(_)
                | ast::ExprKind::Call { .. }
                | ast::ExprKind::MethodCall { .. }
                | ast::ExprKind::Field(..)
                | ast::ExprKind::Index { .. }
        );
        let warning = Unused::Map {
            whole: span,
            head,
            scrutinee: (scrutinee.span, chains),
            param: param.span(),
            body: MapBody {
                block: stmts.then_some(some.body.span),
                arm: some.body.span,
                call: call.span,
            },
            writes: false,
        };
        Some(Candidate { warning, wild })
    }

    /// Records the candidates of the finished `block` that a `map` may stand for.
    pub(in crate::surface::lower::expr) fn judge_maps(&mut self, block: &Block) {
        if self.per.maps.is_empty() {
            return;
        }
        let mut maps = std::mem::take(&mut self.per.maps);
        if self.failed() {
            return;
        }
        // A closure's body is outside the `unsafe` and the limit around the closure.
        walk_block(block, &mut |e| {
            if let ExprKind::Unsafe(b) | ExprKind::Within(_, b) = &e.kind {
                walk_block(b, &mut |x| {
                    maps.remove(&x.id);
                });
            }
        });
        let mut found = Vec::new();
        walk_block(block, &mut |e| {
            if let Some(mut c) = maps.remove(&e.id)
                && let Some(writing) = self.maps(e, c.wild)
            {
                if let Unused::Map { writes, .. } = &mut c.warning {
                    *writes = writing;
                }
                found.push(c.warning);
            }
        });
        found.into_iter().for_each(|w| self.env.uses.map(w));
    }

    /// Whether the closure writes a capture, where `e`, a lowered `match` with the form of a
    /// `map`, is one.
    fn maps(&self, e: &Expr, wild: bool) -> Option<bool> {
        let e = match &e.kind {
            ExprKind::Block(b) => b.tail.as_deref().unwrap_or(e),
            _ => e,
        };
        let ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee,
            arms,
        } = &e.kind
        else {
            return None;
        };
        let payload = |id: ExprId| match self.infer.zonk(self.ity(id)) {
            Ok(Ty::Named(n, _, mut args)) if n == "Option" && args.len() == 1 => args.pop(),
            _ => None,
        };
        let (from, to) = (payload(scrutinee.id)?, payload(e.id)?);
        let decls = &self.env.decls;
        let mut regions = Vec::new();
        to.regions(&mut regions);
        if may_borrow(decls, &to)
            || regions.iter().any(|r| r != "heap" && r != "_")
            || wild && !self.copied(&ITy::from_ty(&from))
        {
            return None;
        }
        let some = arms.iter().find(|a| a.pats[0].variant == "Some");
        let arm = some.filter(|a| a.pats.len() == 1)?;
        if !self.closable(Child::Expr(&arm.body), &mut Vec::new()) {
            return None;
        }
        let mut free = free_names_of(&arm.body);
        for (x, _) in &arm.pats[0].binders {
            free.remove(x.as_str());
        }
        self.captures(&arm.body, &free, may_borrow(decls, &from))
    }

    /// Whether a closure whose body is `body` writes what it captures of `free`, where it may
    /// capture them: it moves none of them. A closure is judged apart from the code around it,
    /// which alone knows that two borrows are distinct: one that writes a capture holds no other
    /// borrow, and one whose payload may borrow (`lent`), from a captured value too, only copies
    /// its captures.
    fn captures(&self, body: &Expr, free: &HashSet<&str>, lent: bool) -> Option<bool> {
        let taken = |id| {
            let ty = self.ity(id);
            match self.infer.shallow_resolve(ty) {
                ITy::Borrow(m, ..) if m.is_mut() => closure::Taken::Reborrowed,
                _ if self.copied(ty) => closure::Taken::Copied,
                _ => closure::Taken::Moved,
            }
        };
        let uses = closure::uses(Child::Expr(body), &|x| free.contains(x), &taken);
        if uses.of.values().any(|u| u.moved.is_some()) {
            return None;
        }
        let writes = uses.of.values().any(|u| u.written);
        if !writes && !lent {
            return Some(false);
        }
        let fits = |x: &str, ty: &ITy| match writes {
            true => {
                let ty = self.infer.zonk_lossy(ty);
                let held = match &ty {
                    Ty::Borrow(_, t, _) if uses.of[x].written => &**t,
                    t => t,
                };
                !may_borrow(&self.env.decls, held)
            }
            false => self.copied(ty),
        };
        (!(writes && lent) && self.all_captures(Child::Expr(body), free, &fits)).then_some(writes)
    }

    /// Whether `fits` holds of every use in `c` of a name of `free`, with its type.
    fn all_captures(
        &self,
        c: Child<'_>,
        free: &HashSet<&str>,
        fits: &impl Fn(&str, &ITy) -> bool,
    ) -> bool {
        if let Child::Expr(e) = c
            && let ExprKind::Var(x) = &e.kind
            && free.contains(x.as_str())
            && !fits(x, self.ity(e.id))
        {
            return false;
        }
        let mut ok = true;
        c.children(|c| ok = ok && self.all_captures(c, free, fits));
        ok
    }

    /// Whether `c`, code in the loops labelled `loops`, stands in a closure as it does here: it
    /// leaves for nothing outside, and rests on no fact the code around it establishes.
    fn closable<'e>(&self, c: Child<'e>, loops: &mut Vec<Option<&'e str>>) -> bool {
        let Child::Expr(e) = c else {
            return self.closable_parts(c, loops);
        };
        let to = |l: &'e Option<String>, loops: &[Option<&str>]| match l {
            Some(l) => loops.contains(&Some(l.as_str())),
            None => !loops.is_empty(),
        };
        match &e.kind {
            ExprKind::Return(_)
            | ExprKind::Resume(..)
            | ExprKind::Cancel(_)
            | ExprKind::Abort(_)
            | ExprKind::OnAbort(..)
            | ExprKind::Hole(..)
            | ExprKind::Par { .. }
            | ExprKind::FieldLoop { .. }
            | ExprKind::ReflectField(..)
            | ExprKind::Reflect(_)
            | ExprKind::ReflectLit { .. }
            | ExprKind::ReflectMatch { .. }
            | ExprKind::VariantMatch { .. } => false,
            ExprKind::Break(l, _) if !to(l, loops) => false,
            ExprKind::Continue(l) if !to(l, loops) => false,
            ExprKind::Call { callee, .. } if !self.factless(callee) => false,
            ExprKind::StructLit(name, ..)
                if (self.env.decls.struct_decl(name)).is_some_and(|s| !s.invariant.is_empty()) =>
            {
                false
            }
            ExprKind::Loop(l, _) | ExprKind::For { label: l, .. } => {
                loops.push(l.as_deref());
                let ok = self.closable_parts(c, loops);
                loops.pop();
                ok
            }
            _ => self.closable_parts(c, loops),
        }
    }

    fn closable_parts<'e>(&self, c: Child<'e>, loops: &mut Vec<Option<&'e str>>) -> bool {
        let mut ok = true;
        c.children(|c| ok = ok && self.closable(c, loops));
        ok
    }

    /// Whether calling `callee` asks for no fact at its entry.
    fn factless(&self, callee: &str) -> bool {
        if let Some(sig) = self.env.decls.fn_sig(callee) {
            return sig.requires.is_empty();
        }
        // The built-ins that judge by no fact, as listed; a name that is none is a callback's.
        Builtin::from_name(callee).is_none_or(|b| {
            matches!(
                b,
                Builtin::Add
                    | Builtin::Sub
                    | Builtin::Mul
                    | Builtin::Div
                    | Builtin::Rem
                    | Builtin::Shl
                    | Builtin::Shr
                    | Builtin::BitAnd
                    | Builtin::BitOr
                    | Builtin::BitXor
                    | Builtin::BitNot
                    | Builtin::Unwrap
                    | Builtin::Expect
                    | Builtin::CheckedAdd
                    | Builtin::CheckedSub
                    | Builtin::CheckedMul
                    | Builtin::CheckedDiv
                    | Builtin::CheckedRem
                    | Builtin::SaturatingAdd
                    | Builtin::SaturatingSub
                    | Builtin::SaturatingMul
                    | Builtin::Bits(_)
                    | Builtin::Convert(_)
                    | Builtin::Float(_)
                    | Builtin::Replace
                    | Builtin::Swap
                    | Builtin::Unbox
            )
        })
    }
}
