//! The capabilities in scope as the pass binds them (`CapScopes`: a body's parameters and root,
//! a closure's boundary, a `with`), and where an abort lands: the targets they give a call, a
//! perform, a `with` and a closure body written here.

use super::*;

/// Capability bindings per lexical scope, each name's indexed.
#[derive(Default)]
pub(super) struct CapScopes {
    scopes: Vec<Vec<(String, CapSig)>>,
    /// Where each bound name is bound (scope, place in it), outermost first: `lookup` takes the
    /// last.
    by_name: HashMap<String, Vec<(usize, usize)>>,
}

impl CapScopes {
    pub(super) fn len(&self) -> usize {
        self.scopes.len()
    }

    pub(super) fn push(&mut self, scope: Vec<(String, CapSig)>) {
        let at = self.scopes.len();
        for (i, (n, _)) in scope.iter().enumerate() {
            self.by_name.entry(n.clone()).or_default().push((at, i));
        }
        self.scopes.push(scope);
    }

    pub(super) fn pop(&mut self) {
        let Some(scope) = self.scopes.pop() else {
            return;
        };
        for (n, _) in scope.iter().rev() {
            if let Some(places) = self.by_name.get_mut(n) {
                places.pop();
                if places.is_empty() {
                    self.by_name.remove(n);
                }
            }
        }
    }

    /// The innermost binding of `name`, the last bound of an innermost scope binding it twice.
    fn lookup(&self, name: &str) -> Option<&CapSig> {
        let &(at, i) = self.by_name.get(name)?.last()?;
        Some(&self.scopes[at][i].1)
    }

    /// The capabilities bound in the scopes from `start` on, outermost first.
    pub(super) fn visible_from(
        &self,
        start: usize,
    ) -> impl DoubleEndedIterator<Item = &(String, CapSig)> + Clone {
        self.scopes[start..].iter().flatten()
    }
}

impl<'a, 'p> BodyElab<'a, 'p> {
    /// The effect of the first capability of consumer `g`'s row no binder in scope serves.
    /// `Alloc` and `Free` are also served through regions, which this pass does not track, so
    /// they are left to the checker (R-Canonical clause 6).
    pub(super) fn canon_missing_cap(&self, g: &str) -> Option<String> {
        let f = self.idx.fn_decl(g)?;
        let visible = self.cap_scopes.visible_from(self.closure_caps);
        let served = |e: &str| (visible.clone()).any(|(_, s)| self.idx.includes(&s.effect, e));
        (f.caps.iter())
            .find(|p| {
                !matches!(self.idx.role(&p.effect), Role::Alloc | Role::Free) && !served(&p.effect)
            })
            .map(|p| p.effect.clone())
    }

    /// The kinds of `effect`'s ops, with `over`'s kinds replacing theirs.
    pub(super) fn op_kinds<'o>(
        &self,
        effect: &str,
        over: impl IntoIterator<Item = (&'o String, Kind)>,
    ) -> Rc<BTreeMap<String, Kind>> {
        let mut kinds = BTreeMap::new();
        if let Some(eff) = self.idx.effect_decl(effect) {
            for op in &eff.ops {
                kinds.insert(op.name.clone(), op.kind);
            }
        }
        for (op, k) in over {
            kinds.insert(op.clone(), k);
        }
        Rc::new(kinds)
    }

    fn cap_param_sig(&self, cp: &CapParam, target: Target) -> CapSig {
        let over = cp.bound.kinds.iter().map(|(op, k)| (op, *k));
        let kinds = self.op_kinds(&cp.effect, over);
        let effect = cp.effect.as_str().into();
        CapSig {
            target,
            effect,
            args: cp.effect_args.iter().map(|(t, _)| t.clone()).collect(),
            kinds,
        }
    }

    pub(super) fn handler_cap_sig(&self, handler: &str, target: Target) -> CapSig {
        let (effect, kinds) = match self.idx.handler(handler) {
            Some(h) => (
                h.effect.as_str().into(),
                self.op_kinds(&h.effect, h.clauses.iter().map(|cl| (&cl.op, cl.kind))),
            ),
            None => ("".into(), Rc::default()),
        };
        CapSig {
            target,
            effect,
            args: Rc::new([]),
            kinds,
        }
    }

    pub(super) fn push_cap_params(&mut self, caps: &[CapParam], target: Target) {
        let scope = caps
            .iter()
            .map(|cp| (cp.name.clone(), self.cap_param_sig(cp, target)))
            .collect();
        self.cap_scopes.push(scope);
    }

    /// A handler's `finally(cap)`: the handler itself, as a capability of its effect.
    pub(super) fn push_handler_cap(&mut self, handler: &str, cap: &str) {
        let sig = self.handler_cap_sig(handler, Target::Boundary);
        self.cap_scopes.push(vec![(cap.to_string(), sig)]);
    }

    /// `main`'s and a test's capabilities are the root's, at the kinds the root implements them (W-Root).
    pub(super) fn push_root_caps(&mut self, caps: &[CapParam]) {
        let scope = caps
            .iter()
            .map(|cp| {
                let args: Vec<Ty> = cp.effect_args.iter().map(|(t, _)| t.clone()).collect();
                let sig = match crate::prelude::root(&cp.effect, &args) {
                    Some(r) => CapSig {
                        target: Target::Boundary,
                        effect: cp.effect.as_str().into(),
                        args: args.as_slice().into(),
                        kinds: Rc::new(
                            r.kinds.iter().map(|&(op, k)| (op.to_string(), k)).collect(),
                        ),
                    },
                    None => self.cap_param_sig(cp, Target::Boundary),
                };
                (cp.name.clone(), sig)
            })
            .collect();
        self.cap_scopes.push(scope);
    }

    fn lookup_cap(&self, name: &str) -> Option<&CapSig> {
        self.cap_scopes.lookup(name)
    }

    fn is_shielded(&self, target: Target) -> bool {
        let Some(sh_depth) = self.shield else {
            return false;
        };
        match target {
            Target::Boundary => true,
            Target::With(id) => self.active_withs[..sh_depth].contains(&id),
        }
    }

    pub(super) fn cap_arg_abort_target(&self, cap: &CapArg) -> Option<Target> {
        // A region's `alloc` and `free` are `tail`: only a named capability may abort.
        let CapArgKind::Name(n) = &cap.kind else {
            return None;
        };
        let sig = self.lookup_cap(n)?;
        let shielded = self.is_shielded(sig.target);
        sig.any_aborts(shielded).then_some(sig.target)
    }

    pub(super) fn caps_abort_targets(&self, caps: &[CapArg]) -> Vec<Target> {
        caps.iter()
            .filter_map(|c| self.cap_arg_abort_target(c))
            .collect()
    }

    /// The targets of the callbacks among `args`, which the callee may call (rule 6: a call of
    /// a callback is an abort point): a closure literal's (`outer_targets`), a `let`-bound
    /// closure's and a callback parameter's own, added to `out` once each.
    pub(super) fn callback_arg_targets(&self, args: &[Expr], out: &mut Vec<Target>) {
        for a in args {
            let mut found = Vec::new();
            match &a.kind {
                ExprKind::Closure { .. } => {
                    self.outer_targets(Child::Expr(a), &mut Vec::new(), &mut found)
                }
                ExprKind::Var(x) => found = self.call_abort_targets(x, &[]),
                _ => {}
            }
            for t in found {
                if !out.contains(&t) {
                    out.push(t);
                }
            }
        }
    }

    pub(super) fn call_abort_targets(&self, callee: &str, caps: &[CapArg]) -> Vec<Target> {
        let mut out = self.caps_abort_targets(caps);
        if let Some(id) = self.lookup_slot(callee) {
            if let Some(targets) = self.closure_targets.get(&id) {
                out.extend(targets);
            } else if let Ty::Fn(f) = &self.slots[id].ty
                && f.limit.as_ref().is_none_or(|e| e.edges_upper().a)
            {
                out.push(Target::Boundary);
            }
        }
        out
    }

    /// Whether `e` may abort past itself.
    pub(super) fn may_abort(&self, e: &Expr) -> bool {
        let mut out = Vec::new();
        self.outer_targets(Child::Expr(e), &mut Vec::new(), &mut out);
        !out.is_empty()
    }

    /// Where the aborts of a closure body written here land: the capabilities it uses that are
    /// bound outside it (`inner` names those bound inside), resolved in the current scope.
    pub(super) fn outer_targets<'e>(
        &self,
        n: Child<'e>,
        inner: &mut Vec<&'e str>,
        out: &mut Vec<Target>,
    ) {
        // The capability a `with` binds in its body.
        let mut bound = None;
        match n {
            Child::Expr(e) => match &e.kind {
                ExprKind::Perform { cap, op, .. } => {
                    if !inner.contains(&cap.as_str()) {
                        out.extend(self.perform_abort_target(cap, op));
                    }
                }
                ExprKind::Call {
                    callee, caps, args, ..
                } => {
                    self.outer_cap_targets(caps, inner, out);
                    let passed = args.iter().filter_map(|a| match &a.kind {
                        ExprKind::Var(x) => Some(x),
                        _ => None,
                    });
                    for f in passed.chain([callee]) {
                        if !inner.contains(&f.as_str()) {
                            out.extend(self.call_abort_targets(f, &[]));
                        }
                    }
                }
                ExprKind::Dyn { cap, .. } | ExprKind::New { cap, .. } => {
                    self.outer_cap_targets(std::slice::from_ref(cap), inner, out)
                }
                ExprKind::Destroy {
                    caps: Some(caps), ..
                } => self.outer_cap_targets(caps, inner, out),
                ExprKind::With { cap, caps, .. } | ExprKind::WithCanon { cap, caps, .. } => {
                    self.outer_cap_targets(caps, inner, out);
                    bound = Some(cap.as_str());
                }
                ExprKind::Closure { caps, body, .. } => {
                    let bound = caps.iter().map(|c| c.name.as_str());
                    return self.body_outer_targets(body, bound, inner, out);
                }
                _ => {}
            },
            Child::Block(_) => {}
        }
        n.children(|c| match c {
            Child::Block(b) => self.body_outer_targets(b, bound, inner, out),
            Child::Expr(_) => self.outer_targets(c, inner, out),
        });
    }

    /// `outer_targets` of `body`, inside binders `bound` as well.
    fn body_outer_targets<'e>(
        &self,
        body: &'e Block,
        bound: impl IntoIterator<Item = &'e str>,
        inner: &mut Vec<&'e str>,
        out: &mut Vec<Target>,
    ) {
        let mark = inner.len();
        inner.extend(bound);
        self.outer_targets(Child::Block(body), inner, out);
        inner.truncate(mark);
    }

    fn outer_cap_targets(&self, caps: &[CapArg], inner: &[&str], out: &mut Vec<Target>) {
        for c in caps {
            let bound_inside =
                matches!(&c.kind, CapArgKind::Name(n) if inner.contains(&n.as_str()));
            if !bound_inside && let Some(t) = self.cap_arg_abort_target(c) {
                out.push(t);
            }
        }
    }

    pub(super) fn perform_abort_target(&self, cap: &str, op: &str) -> Option<Target> {
        let sig = self.lookup_cap(cap)?;
        let shielded = self.is_shielded(sig.target);
        sig.op_aborts(op, shielded).then_some(sig.target)
    }
}
