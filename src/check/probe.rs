//! The recorder a probing check carries (`Probe`): one line's beliefs for `explain`
//! (`LineProbe`, its `Event`s and `TypedExpr`s), or the run-order edges for `run_graph`
//! (`SiteProbe`). Plain state the checker appends to; `explain` and `graph` render it.

use super::*;
use std::collections::BTreeMap;
use std::sync::Arc;

/// An expression the check typed: where it is written, which node it is, and its type.
pub struct TypedExpr {
    pub span: Span,
    pub id: ExprId,
    pub ty: Ty,
}

impl TypedExpr {
    pub(super) fn of(e: &Expr, ty: &Ty) -> Self {
        TypedExpr {
            span: e.span,
            id: e.id,
            ty: ty.clone(),
        }
    }
}
pub(super) struct Event {
    /// Where it happened, rendered.
    pub(super) at: String,
    /// What it shows; empty for a literal, recorded for its type alone.
    pub(super) lines: Vec<String>,
    /// A callee summary use: the callee instance, its function and the summary used.
    pub(super) used: Option<(usize, String, Arc<InstSummary>)>,
    /// A checked expression and its type.
    pub(super) expr: Option<TypedExpr>,
}

/// The recorder a probing `Checker` carries: one line's beliefs (`explain`), or the run-order
/// edges the check visits (`run_graph`).
pub(super) enum Probe<'p> {
    Line(LineProbe<'p>),
    Sites(SiteProbe),
}

/// What `explain` records.
pub(super) struct LineProbe<'p> {
    pub(super) sm: &'p SourceMap,
    /// The explained bytes (one line's for `explain`), `None` when its file has no such line.
    pub(super) line: Option<Span>,
    pub(super) records: Records,
    pub(super) stmts: Vec<Span>,
    /// Events of the instance pass in progress, or of code checked outside any instance.
    pub(super) events: Vec<Event>,
    pub(super) decls: Vec<Event>,
    /// Per instance: how many passes checked it, and the events of the last one.
    pub(super) passes: BTreeMap<usize, (u32, Vec<Event>)>,
}

/// What a line probe records.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Records {
    /// The flow state, edges, summaries and diagnostics there, and each expression's type
    /// (`explain`).
    Beliefs,
    /// Each expression's type alone (`explain_types`).
    Types,
}

/// A statement, or a block's tail, about to be checked.
pub(super) enum Point<'a> {
    Stmt(&'a Stmt),
    Tail(&'a Expr),
}

impl Probe<'_> {
    /// An instance pass starts: what came before belongs to no instance.
    pub(super) fn begin(&mut self) {
        match self {
            Probe::Line(p) => {
                p.decls.append(&mut p.events);
                p.stmts.clear();
            }
            Probe::Sites(p) => p.begin(),
        }
    }
    /// The pass of instance `id` ends; it supersedes the instance's earlier passes.
    pub(super) fn end(&mut self, id: usize) {
        match self {
            Probe::Line(p) => {
                let pass = p.passes.entry(id).or_default();
                pass.0 += 1;
                pass.1 = std::mem::take(&mut p.events);
            }
            Probe::Sites(p) => p.end(id),
        }
    }
    pub(super) fn mark(&self) -> usize {
        match self {
            Probe::Line(p) => p.events.len(),
            Probe::Sites(p) => p.mark(),
        }
    }
    /// Drops what a ghost run (a loop iteration before the fixpoint) recorded since `mark`.
    pub(super) fn rollback(&mut self, mark: usize) {
        match self {
            Probe::Line(p) => p.events.truncate(mark),
            Probe::Sites(p) => p.rollback(mark),
        }
    }
}

/// What `run_graph` records: the edges of the pass in progress, of code checked outside any
/// instance, and of each instance's last pass.
#[derive(Default)]
pub(super) struct SiteProbe {
    pub(super) edges: Vec<Edge>,
    pub(super) decls: Vec<Edge>,
    pub(super) passes: BTreeMap<usize, Vec<Edge>>,
}

impl SiteProbe {
    pub(super) fn begin(&mut self) {
        self.decls.append(&mut self.edges);
    }
    pub(super) fn end(&mut self, id: usize) {
        self.passes.insert(id, std::mem::take(&mut self.edges));
    }
    pub(super) fn mark(&self) -> usize {
        self.edges.len()
    }
    pub(super) fn rollback(&mut self, mark: usize) {
        self.edges.truncate(mark);
    }
}
