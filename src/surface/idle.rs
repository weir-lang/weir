//! `S-UnusedHandler` (surface.md §12): a `with H { … }` around a callback's call that never reaches
//! `H`, since the callback performs where it was written. Judged on the elaborated program, where
//! every use of a capability is written, so it needs no guess: a body that does not name the
//! capability cannot run one of `H`'s clauses. A handler with a `finally` runs that at the
//! `with`'s end and is not judged, nor is a body holding a drop whose capabilities Core W resolves
//! itself, or a hole. A `with` that calls no callback is not either: nothing in it could mislead,
//! and a test installs a handler to show that nothing reaches it.

use super::{SRule, SurfaceError, Tag};
use crate::check::{free_names, walk_block};
use crate::syntax::{Block, Expr, ExprKind, FileId, Guard, Param, Program, Ty};

/// A warning per idle `with` of the files `judged`.
pub(super) fn idle_withs(program: &Program, judged: &[FileId]) -> Vec<SurfaceError> {
    let mut out = Vec::new();
    for f in &program.fns {
        in_body(program, judged, &f.body, &f.params, &mut out);
    }
    for h in &program.handlers {
        for c in &h.clauses {
            in_body(program, judged, &c.body, &c.params, &mut out);
        }
        if let Some(b) = &h.finally {
            in_body(program, judged, b, &[], &mut out);
        }
    }
    out
}

fn in_body(
    program: &Program,
    judged: &[FileId],
    b: &Block,
    params: &[Param],
    out: &mut Vec<SurfaceError>,
) {
    walk_block(b, &mut |e| {
        let ExprKind::With {
            cap,
            handler,
            handler_span,
            body,
            ..
        } = &e.kind
        else {
            return;
        };
        if !judged.contains(&handler_span.file) || free_names([], body).contains(cap.as_str()) {
            return;
        }
        let Some(h) = program.handlers.iter().find(|h| h.name == *handler) else {
            return;
        };
        let Some((name, call)) = callback(body, params) else {
            return;
        };
        if h.finally.is_some() || unsettled(body) {
            return;
        }
        let msg = format!(
            "nothing in this `with` performs `{}`, so `{handler}` handles nothing",
            h.effect
        );
        let mut w = SurfaceError::new(SRule::UnusedHandler, *handler_span, msg);
        w.tag = Some(Tag::Unnecessary);
        let note = format!(
            "`{name}` performs where it was written, whatever handler is installed around its call: name the effect in its type's row, `with {}`, to supply it here",
            h.effect
        );
        w.notes.push((call.span, note));
        out.push(w);
    });
}

/// Whether `b` holds a drop that takes its capabilities from the scope by Core W's own rules, or
/// a hole that something may yet fill.
fn unsettled(b: &Block) -> bool {
    let mut found = false;
    walk_block(b, &mut |e| {
        found |= match &e.kind {
            ExprKind::Destroy { caps, .. } => caps.is_none(),
            ExprKind::Discard(_)
            | ExprKind::Hole(..)
            | ExprKind::OnAbort(_, Guard::Canonical(..)) => true,
            ExprKind::Closure { moves, .. } => {
                (moves.iter()).any(|m| matches!(m.guard, Some(Guard::Canonical(..))))
            }
            _ => false,
        }
    });
    found
}

/// The first call in `b` of a callback among `params`, with its name.
fn callback<'a>(b: &'a Block, params: &[Param]) -> Option<(&'a str, &'a Expr)> {
    let mut found = None;
    walk_block(b, &mut |e| {
        if found.is_none()
            && let ExprKind::Call { callee, .. } = &e.kind
            && (params.iter()).any(|p| p.name == *callee && matches!(p.ty, Ty::Fn(_)))
        {
            found = Some((callee.as_str(), e));
        }
    });
    found
}
