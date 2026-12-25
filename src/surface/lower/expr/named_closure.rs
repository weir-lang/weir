//! A closure a `let` names, where a closure passed for an `Fn` bound is made of it (surface.md §5,
//! decision 16543): the name passed for the bound is its literal there, and a call of it in such
//! a closure's body calls the literal, bound again in the body. A closure's captures are the
//! locals themselves, and where it would perform on another capability than where it is written
//! the use is refused (`same_caps`), so it means the same at each.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::construct::ClosureLit;
use super::{BodyLowerer, Local};
use crate::surface::lower::caps::{CapEntry, CapScope};
use crate::surface::lower::closure::PLACEHOLDER;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::{Expr, ExprKind, Span, Stmt};

/// The literal a `let` binds, the innermost local of each name it sees and the capabilities.
pub(super) struct NamedClosure {
    lit: ast::Expr,
    sees: HashMap<String, Local>,
    caps: CapScope,
}

impl NamedClosure {
    /// What it sees from the body of the closures a local of its name is captured by, `core` the
    /// name it has there: one placeholder deeper for each.
    fn sees_at(&self, core: &str) -> HashMap<String, Local> {
        let mut at = String::new();
        let mut rest = core;
        while let Some(r) = rest.strip_prefix(PLACEHOLDER) {
            at.push_str(PLACEHOLDER);
            rest = r;
        }
        let see = |(n, l): (&String, &Local)| {
            let core = format!("{at}{}", l.core);
            (n.clone(), Local { core, ..l.clone() })
        };
        self.sees.iter().map(see).collect()
    }
}

/// Calls `f` on each local the closures named by those of `visible` see, and those the closures
/// they name do.
pub(super) fn each_seen(visible: &HashMap<String, Local>, f: &mut dyn FnMut(&str, &Local)) {
    for l in visible.values() {
        if let Some(named) = &l.closure {
            let sees = named.sees_at(&l.core);
            for (n, l) in &sees {
                f(n, l);
            }
            each_seen(&sees, f);
        }
    }
}

impl BodyLowerer<'_> {
    /// The locals in scope, the innermost of each name.
    pub(super) fn visible(&self) -> HashMap<String, Local> {
        let mut visible: HashMap<String, Local> = HashMap::new();
        for scope in &self.locals {
            visible.extend(scope.iter().map(|(n, l)| (n.clone(), l.clone())));
        }
        visible
    }

    /// What a `let` keeps of its initialiser `init`: a closure literal with no `move(…)` list,
    /// lowered with no error, `before` the errors there were.
    pub(super) fn name_closure(&self, init: &ast::Expr, before: usize) -> Option<Rc<NamedClosure>> {
        let ast::ExprKind::Closure { moves, .. } = &init.kind else {
            return None;
        };
        (moves.is_empty() && self.errors.len() == before).then(|| {
            Rc::new(NamedClosure {
                lit: init.clone(),
                sees: self.visible(),
                caps: self.caps.clone(),
            })
        })
    }

    /// Local `name`, a closure a `let` names, where the closure-trait bound on `expected` asks
    /// for a value of its own: its literal, there.
    pub(super) fn pass_named(
        &mut self,
        id: &ast::Ident,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let name = &id.name;
        let local = self.local(name)?;
        let named = local.closure.clone()?;
        let sees = named.sees_at(&local.core);
        let bound = self.fn_bound(expected)?;
        self.read_local(name);
        let (errors, closures) = (self.errors.len(), self.fn_closures.len());
        let made = self.seeing(sees, |s| {
            s.lower_fn_closure(bound, literal(&named.lit), named.lit.span, expected)
        });
        if self.errors.len() == errors && self.fn_closures.len() > closures {
            // Its row holds the effects its body performs, each at its defaults (R-Canon
            // clause 2), and the innermost capability of one in scope is what a call supplies.
            let row = (self.fn_closures.last()).map_or(&[][..], |c| &c.caps[..]);
            let here: Vec<CapEntry> = (row.iter())
                .filter_map(|c| {
                    let args = self.env.decls.effect_iargs(&c.effect, Vec::new());
                    self.caps.of_effect(&c.effect).find(|c| c.args == args)
                })
                .cloned()
                .collect();
            self.same_caps((name, &named), &here, "passed here", id.span);
        }
        Some(made)
    }

    /// Reports the use at `span` of closure `name`, `used` how, where one of the capabilities
    /// `here` it performs on there is another than it performs on where it is written: the name
    /// would mean one thing at one use and another at the next.
    fn same_caps(
        &mut self,
        (name, named): (&str, &NamedClosure),
        here: &[CapEntry],
        used: &str,
        span: Span,
    ) {
        for c in here {
            let resolved = |c: &CapEntry| -> Vec<ITy> {
                c.args.iter().map(|t| self.infer.resolve(t)).collect()
            };
            let args = resolved(c);
            let effect = c.effect.name();
            let there = (named.caps.of_effect(effect))
                .find(|t| ITy::same_up_to_regions(&resolved(t), &args))
                .map(CapEntry::instance);
            let here = c.instance();
            if there.as_ref() == Some(&here) {
                continue;
            }
            let shown = self.env.scope.declared_name(effect).to_string();
            let msg = format!(
                "`{name}` performs `{shown}` on the capability in scope where it is written, and {used} it would perform on another: use it outside the `with` that installs that one, or write the closure here, which then performs on it"
            );
            let mut e = SurfaceError::new(SRule::Cap, span, msg);
            let mut note = |at: Option<Span>, msg: &str| {
                e.notes.extend(at.map(|at| (at, msg.to_string())));
            };
            note(Some(named.lit.span), "the closure is written here");
            note(
                there.and_then(|c| c.1),
                "where it is written, this one is in scope",
            );
            note(here.1, "at this use, this one is");
            self.errors.push(e);
            return;
        }
    }

    /// A call `name(args)` in the body of a closure passed for an `Fn` bound, `local` a closure a
    /// `let` around it names: `{ let name = <its literal>; name(args) }`.
    pub(super) fn call_named(
        &mut self,
        (name, local): (&str, &Local),
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let named = local.closure.clone()?;
        let ast::ExprKind::Closure {
            rparams,
            params,
            ret,
            row,
            body,
            moves,
        } = &named.lit.kind
        else {
            unreachable!("a named closure is a literal")
        };
        let at = named.lit.span;
        let (errors, start) = (self.errors.len(), self.expr_itys.len() as u32);
        let (init, ty) = self.seeing(named.sees_at(&local.core), |s| {
            let of = local.ty.clone();
            s.lower_closure(
                rparams,
                params,
                ret.as_ref(),
                row,
                moves,
                body,
                at,
                Some(&of),
            )
        });
        if self.errors.len() == errors
            && let ExprKind::Closure { body, .. } = &init.kind
        {
            let mut used = HashSet::new();
            crate::surface::lower::rows::caps_used(body, &mut used);
            used.extend(self.deferred_caps_since(start));
            let mut here: Vec<CapEntry> = (used.iter())
                .filter_map(|c| self.caps.passed_as(c).cloned())
                .collect();
            here.sort_unstable_by(|a, b| a.effect.name().cmp(b.effect.name()));
            self.same_caps((name, &named), &here, "called here", span);
        }
        self.push_scope();
        let core = self.bind_local(name, None, ty.clone());
        let (call, ret) = self.lower_local_call(&core, ty, None, None, args, span, expected);
        self.pop_scope();
        let bind = Stmt::Let {
            name: core,
            ty: None,
            ty_span: Span::default(),
            init,
            span: at,
        };
        let block = self.mk_block(vec![bind], Some(Box::new(call)), span, span);
        Some(self.typed(ExprKind::Block(block), span, ret))
    }

    /// What `f` makes with the locals `sees` in scope and no other.
    fn seeing<T>(&mut self, sees: HashMap<String, Local>, f: impl FnOnce(&mut Self) -> T) -> T {
        let locals = std::mem::replace(&mut self.locals, vec![sees]);
        let made = f(self);
        self.locals = locals;
        made
    }
}

/// The parts of closure literal `e`.
fn literal(e: &ast::Expr) -> ClosureLit<'_> {
    let ast::ExprKind::Closure {
        rparams,
        params,
        ret,
        row,
        body,
        moves,
    } = &e.kind
    else {
        unreachable!("a named closure is a literal")
    };
    ClosureLit {
        rparams,
        params,
        ret: ret.as_ref(),
        row,
        moves,
        body,
    }
}
