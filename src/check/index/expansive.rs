//! W-Type's instantiation graph: the expansive uses that make monomorphisation infinite
//! (ECMA-335 II.9.2), found once from the declarations.

use super::*;

/// A use, inside generic item `item`, of `used` that nests one of `item`'s type parameters in a
/// larger type argument and lies on a cycle of the instantiation graph, so monomorphising
/// `item` never runs out of new instances. With `cap`, a call that on a cycle of the capability
/// graph supplies a capability parameter an instance holding one of its own unit's (`cap_growth`):
/// `item` is then the callee, and `used` the instance the call makes, sketched.
#[derive(Clone, Debug, PartialEq)]
pub(in crate::check) struct ExpansiveUse {
    item: String,
    used: String,
    span: Span,
    cap: bool,
}

impl Index<'_> {
    /// W-Type: where each expansive use is and why monomorphisation from it would not
    /// terminate.
    pub(in crate::check) fn expansive_reports(&self) -> impl Iterator<Item = (Span, String)> + '_ {
        self.expansive.iter().map(|u| {
            let msg = match u.cap {
                false => format!(
                    "`{}` uses `{}`, which leads back to `{}` at an ever larger type argument, so monomorphisation would not terminate",
                    u.item, u.used, u.item
                ),
                true => format!(
                    "`{}` is instantiated inside its own instances, each a new one (`{}`), so its monomorphisation would not end: a recursive call under a forwarding handler installed around it makes a new instance per level",
                    u.item, u.used
                ),
            };
            (u.span, msg)
        })
    }
}

/// What a capability name supplies where it is written: the capability parameters of the
/// enclosing function or handler it holds, and whether through an instance a `with` made of
/// them (the handler it installed).
#[derive(Clone)]
struct CapSrc<'p> {
    params: Vec<usize>,
    through: Option<&'p str>,
}

/// One supply of a capability parameter: from the enclosing unit's parameter `from` to the
/// callee's or installed handler's parameter `to`; `grows` names the call when the supply is
/// an instance holding `from` (callee, the instance's handler, where).
struct CapEdge<'p> {
    from: (&'p str, usize),
    to: (&'p str, usize),
    grows: Option<(&'p str, &'p str, Span)>,
}

/// A function's or handler's code as `cap_walk` reads it: its name and capability parameters,
/// and the names `with`s and closures bound around the code being read.
struct CapUnit<'p> {
    name: &'p str,
    params: &'p [CapParam],
    scope: Vec<(&'p str, CapSrc<'p>)>,
}

impl<'p> CapUnit<'p> {
    /// What capability argument `a` supplies here.
    fn resolve(&self, a: &'p CapArg) -> CapSrc<'p> {
        let none = CapSrc {
            params: Vec::new(),
            through: None,
        };
        let CapArgKind::Name(n) = &a.kind else {
            return none;
        };
        if let Some((_, s)) = self.scope.iter().rev().find(|(m, _)| m == n) {
            return s.clone();
        }
        CapSrc {
            params: self
                .params
                .iter()
                .position(|p| p.name == *n)
                .into_iter()
                .collect(),
            through: None,
        }
    }

    /// The edges of supplying `caps` to `to`'s capability parameters at `at`.
    fn supply(&self, to: &'p str, caps: &'p [CapArg], at: Span, out: &mut Vec<CapEdge<'p>>) {
        for (j, a) in caps.iter().enumerate() {
            let s = self.resolve(a);
            for &p in &s.params {
                out.push(CapEdge {
                    from: (self.name, p),
                    to: (to, j),
                    grows: s.through.map(|h| (to, h, at)),
                });
            }
        }
    }

    /// `body` with `cap` bound to an instance of `through` made of `caps`.
    fn bind(
        &mut self,
        (cap, through, caps): (&'p str, &'p str, &'p [CapArg]),
        body: &'p Block,
        out: &mut Vec<CapEdge<'p>>,
    ) {
        let params = caps.iter().flat_map(|a| self.resolve(a).params).collect();
        let through = Some(through);
        self.scope.push((cap, CapSrc { params, through }));
        self.walk(Child::Block(body), out);
        self.scope.pop();
    }

    /// The capability edges of code `c`. A call's callee may be no function (a closure, a
    /// built-in): its node then has no edge out, so it closes no cycle.
    fn walk(&mut self, c: Child<'p>, out: &mut Vec<CapEdge<'p>>) {
        let Child::Expr(e) = c else {
            return c.children(|k| self.walk(k, out));
        };
        match &e.kind {
            ExprKind::With {
                cap,
                handler,
                caps,
                args,
                body,
                ..
            } => {
                self.supply(handler, caps, e.span, out);
                for a in args {
                    self.walk(Child::Expr(a), out);
                }
                self.bind((cap, handler, caps), body, out);
            }
            ExprKind::WithCanon {
                cap,
                effect,
                caps,
                body,
                ..
            } => self.bind((cap, effect, caps), body, out),
            ExprKind::Call { callee, caps, .. } => {
                self.supply(callee, caps, e.span, out);
                c.children(|k| self.walk(k, out));
            }
            ExprKind::Closure { caps, .. } => {
                let n = self.scope.len();
                for cp in caps {
                    let none = CapSrc {
                        params: Vec::new(),
                        through: None,
                    };
                    self.scope.push((&cp.name, none));
                }
                c.children(|k| self.walk(k, out));
                self.scope.truncate(n);
            }
            _ => c.children(|k| self.walk(k, out)),
        }
    }
}

/// W-Type clause 13's capability sentence: the capability graph has a node per capability
/// parameter of a function or handler and an edge from each to each parameter a call or a
/// `with` in its code supplies it to, growing where the supply is an instance a `with` made
/// holding it. A cycle through a growing edge makes a new instance of its callee at each turn
/// (`lvl[Fwd[Fwd[…]]]`), as an expansive type argument does: one report per callee.
fn cap_growth<'p>(prog: &'p Program) -> Vec<ExpansiveUse> {
    let mut edges = Vec::new();
    let unit = |name: &'p String, params| CapUnit {
        name,
        params,
        scope: Vec::new(),
    };
    for f in &prog.fns {
        unit(&f.name, &f.caps).walk(Child::Block(&f.body), &mut edges);
    }
    for h in &prog.handlers {
        let mut u = unit(&h.name, &h.caps);
        for b in (h.clauses.iter().map(|c| &c.body)).chain(&h.finally) {
            u.walk(Child::Block(b), &mut edges);
        }
    }
    if edges.iter().all(|e| e.grows.is_none()) {
        return Vec::new();
    }
    let mut node: HashMap<(&str, usize), usize> = HashMap::new();
    let mut id = |k| {
        let n = node.len();
        *node.entry(k).or_insert(n)
    };
    let ends: Vec<(usize, usize)> = edges.iter().map(|e| (id(e.from), id(e.to))).collect();
    let mut succ = vec![Vec::new(); node.len()];
    for &(f, t) in &ends {
        succ[f].push(t);
    }
    let mut comp = vec![0; succ.len()];
    for (c, members) in tarjan(&succ).into_iter().enumerate() {
        for m in members {
            comp[m] = c;
        }
    }
    let mut out: Vec<ExpansiveUse> = Vec::new();
    for (e, &(f, t)) in edges.iter().zip(&ends) {
        if let Some((callee, through, span)) = e.grows
            && comp[f] == comp[t]
            && !out.iter().any(|u| u.item == callee)
        {
            out.push(ExpansiveUse {
                item: callee.to_string(),
                used: format!("{callee}[{through}[…]]"),
                span,
                cap: true,
            });
        }
    }
    out
}

/// `target<args>` written at `span` inside an item.
struct Use<'p> {
    target: &'p str,
    args: Vec<&'p Ty>,
    span: Span,
}

/// Calls `f` on `t` and every type written inside it, `fn` capability arguments included.
fn walk_ty<'p>(t: &'p Ty, f: &mut impl FnMut(&'p Ty)) {
    f(t);
    t.children().for_each(|t| walk_ty(t, f));
}

fn ty_uses<'p>(t: &'p Ty, span: Span, out: &mut Vec<Use<'p>>) {
    walk_ty(t, &mut |t| match t {
        Ty::Named(n, _, args) => out.push(Use {
            target: n,
            args: args.iter().collect(),
            span,
        }),
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => f.caps.iter().for_each(|c| {
            out.push(Use {
                target: &c.effect,
                args: c.effect_args.iter().map(|(t, _)| t).collect(),
                span,
            })
        }),
        _ => {}
    });
}

fn targ_uses<'p>(
    target: Option<&'p str>,
    targs: &'p [(Ty, Span)],
    span: Span,
    out: &mut Vec<Use<'p>>,
) {
    if let Some(target) = target {
        let args = targs.iter().map(|(t, _)| t).collect();
        out.push(Use { target, args, span });
    }
    for (t, s) in targs {
        ty_uses(t, *s, out);
    }
}

fn cap_uses<'p>(caps: &'p [CapParam], out: &mut Vec<Use<'p>>) {
    for c in caps {
        targ_uses(Some(&c.effect), &c.effect_args, c.span, out);
    }
}

fn param_uses<'p>(ps: &'p [Param], out: &mut Vec<Use<'p>>) {
    for p in ps {
        ty_uses(&p.ty, p.ty_span, out);
    }
}

fn block_uses<'p>(idx: &Decls<'p>, b: &'p Block, out: &mut Vec<Use<'p>>) {
    // A variant's constructor names its enum's instance.
    let enum_of = |n: &str| idx.variant(n).map(|(en, _)| en.name.as_str());
    walk_nodes(b, &mut |n| match n {
        Node::Let(_, _, Some((t, s)), _) => ty_uses(t, s, out),
        Node::Let(..) => {}
        Node::Expr(e) => match &e.kind {
            ExprKind::New {
                init: NewInit::Value(_),
                ..
            } => {}
            ExprKind::StructLit(n, targs, _) => targ_uses(Some(n), targs, e.span, out),
            ExprKind::New { name: n, targs, .. } => {
                targ_uses(enum_of(n).or(Some(n)), targs, e.span, out)
            }
            ExprKind::Call { callee, targs, .. } => {
                let target = match idx.fn_decl(callee) {
                    Some(f) => Some(f.name.as_str()),
                    None => enum_of(callee),
                };
                targ_uses(target, targs, e.span, out)
            }
            ExprKind::With { handler, targs, .. } => targ_uses(Some(handler), targs, e.span, out),
            ExprKind::WithCanon { effect, targs, .. } => {
                targ_uses(Some(effect), targs, e.span, out)
            }
            ExprKind::FieldLoop {
                domain: LoopDomain::Variants(t, s) | LoopDomain::Fields(t, s),
                ..
            }
            | ExprKind::ReflectLit {
                domain: LoopDomain::Variants(t, s) | LoopDomain::Fields(t, s),
                ..
            }
            | ExprKind::Reflect(ReflectQuery::TypeName(t, s)) => ty_uses(t, *s, out),
            ExprKind::Closure {
                caps, params, ret, ..
            } => {
                cap_uses(caps, out);
                param_uses(params, out);
                ty_uses(ret, e.span, out);
            }
            ExprKind::Hole(_, Some((t, s))) => ty_uses(t, *s, out),
            _ => {}
        },
    });
}

/// The type parameters of a generic item and every use its declaration and code write.
struct Item<'p> {
    name: &'p str,
    params: Vec<&'p str>,
    uses: Vec<Use<'p>>,
    /// A struct's canonical consumer, instantiated at the struct's own arguments.
    consumer: Option<&'p str>,
}

/// Every generic item (non-generic ones start no edge of the instantiation graph).
fn items<'p>(idx: &Decls<'p>) -> Vec<Item<'p>> {
    let prog = idx.program();
    let item = |name: &'p String, tps: &'p [TypeParam]| {
        let params: Vec<&str> = TypeParam::types(tps).map(|tp| tp.name.as_str()).collect();
        if params.is_empty() {
            return None;
        }
        let mut uses = Vec::new();
        for tp in tps {
            if let Some((t, s)) = &tp.default {
                ty_uses(t, *s, &mut uses);
            }
        }
        Some(Item {
            name,
            params,
            uses,
            consumer: None,
        })
    };
    let mut out = Vec::new();
    for s in &prog.structs {
        let Some(mut it) = item(&s.name, &s.tparams) else {
            continue;
        };
        param_uses(&s.fields, &mut it.uses);
        if let Some(d) = &s.drop {
            cap_uses(&d.caps, &mut it.uses);
            block_uses(idx, &d.body, &mut it.uses);
        }
        it.consumer = s.on_abort.as_deref();
        out.push(it);
    }
    for e in &prog.enums {
        let Some(mut it) = item(&e.name, &e.tparams) else {
            continue;
        };
        for (t, s) in e.variants.iter().flat_map(|v| &v.fields) {
            ty_uses(t, *s, &mut it.uses);
        }
        out.push(it);
    }
    for e in &prog.effects {
        let Some(mut it) = item(&e.name, &e.tparams) else {
            continue;
        };
        for o in &e.ops {
            param_uses(&o.params, &mut it.uses);
            ty_uses(&o.ret, o.ret_span, &mut it.uses);
        }
        out.push(it);
    }
    for f in &prog.fns {
        let Some(mut it) = item(&f.name, &f.tparams) else {
            continue;
        };
        cap_uses(&f.caps, &mut it.uses);
        param_uses(&f.params, &mut it.uses);
        ty_uses(&f.ret, f.ret_span, &mut it.uses);
        block_uses(idx, &f.body, &mut it.uses);
        out.push(it);
    }
    for h in &prog.handlers {
        let Some(mut it) = item(&h.name, &h.tparams) else {
            continue;
        };
        cap_uses(&h.caps, &mut it.uses);
        targ_uses(Some(&h.effect), &h.effect_args, h.span, &mut it.uses);
        param_uses(&h.fields, &mut it.uses);
        for c in &h.clauses {
            param_uses(&c.params, &mut it.uses);
            block_uses(idx, &c.body, &mut it.uses);
        }
        if let Some(b) = &h.finally {
            block_uses(idx, b, &mut it.uses);
        }
        out.push(it);
    }
    out
}

pub(in crate::check) fn mentions(t: &Ty, p: &str) -> bool {
    let mut found = false;
    walk_ty(t, &mut |t| found |= matches!(t, Ty::Param(q) if q == p));
    found
}

/// The expansive uses of the program: the instantiation graph has a node per type parameter of
/// a generic item and an edge from each parameter to each argument position of a use whose
/// argument mentions it, expansive unless the argument is the parameter itself (ECMA-335
/// II.9.2). Monomorphisation terminates iff no cycle crosses an expansive edge.
pub(super) fn expansive_uses(idx: &Decls<'_>) -> Vec<ExpansiveUse> {
    let items = items(idx);
    let mut node: HashMap<(&str, usize), usize> = HashMap::new();
    let mut id = |k| {
        let n = node.len();
        *node.entry(k).or_insert(n)
    };
    // (from, to, the expansive use as (item, use) indices)
    let mut edges = Vec::new();
    for (ii, it) in items.iter().enumerate() {
        for (pi, p) in it.params.iter().enumerate() {
            let from = id((it.name, pi));
            for (ui, u) in it.uses.iter().enumerate() {
                for (j, a) in u.args.iter().enumerate() {
                    if matches!(a, Ty::Param(q) if q == p) {
                        edges.push((from, id((u.target, j)), None));
                    } else if mentions(a, p) {
                        edges.push((from, id((u.target, j)), Some((ii, ui))));
                    }
                }
            }
            if let Some(g) = it.consumer {
                edges.push((from, id((g, pi)), None));
            }
        }
    }
    let mut succ = vec![Vec::new(); node.len()];
    for (f, t, _) in &edges {
        succ[*f].push(*t);
    }
    // An edge lies on a cycle iff its ends share a strongly connected component.
    let mut comp = vec![0; succ.len()];
    for (c, members) in tarjan(&succ).into_iter().enumerate() {
        for m in members {
            comp[m] = c;
        }
    }
    let mut out: Vec<ExpansiveUse> = Vec::new();
    let mut reported = HashSet::new();
    for (f, t, exp) in &edges {
        if let Some((ii, ui)) = *exp
            && !reported.contains(&ii)
            && comp[*t] == comp[*f]
        {
            reported.insert(ii);
            let u = &items[ii].uses[ui];
            let args: Vec<Ty> = u.args.iter().map(|t| (*t).clone()).collect();
            out.push(ExpansiveUse {
                item: items[ii].name.to_string(),
                used: fmt_effect(u.target, &args),
                span: u.span,
                cap: false,
            });
        }
    }
    out.extend(cap_growth(idx.program()));
    out
}

/// Where W-Type clause 13's capability sentence refuses `prog` (`cap_growth`): each call or
/// `with` on a cycle of the capability graph supplying an instance that holds its own unit's
/// capability. `weir kernel` keeps such a program outside the fragment, the model having no
/// capability graph (decision 15430).
pub fn growing_supplies(prog: &Program) -> Vec<Span> {
    cap_growth(prog).into_iter().map(|u| u.span).collect()
}
