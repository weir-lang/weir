//! R-UnusedCap: a capability parameter no code of its unit resolves or is supplied, and its
//! signature does not need, is rejected.

use super::*;

/// The code unit whose capability parameters are judged, with its bodies.
pub(super) enum Owner<'p> {
    Fn(Box<Callee<'p>>),
    Handler(&'p HandlerDecl),
}

impl<'p> Owner<'p> {
    fn caps(&self) -> &'p [CapParam] {
        match self {
            Owner::Fn(f) => f.caps,
            Owner::Handler(h) => &h.caps,
        }
    }

    fn tparams(&self) -> &'p [TypeParam] {
        match self {
            Owner::Fn(f) => f.tparams,
            Owner::Handler(h) => &h.tparams,
        }
    }

    fn span(&self) -> Span {
        match self {
            Owner::Fn(f) => f.span,
            Owner::Handler(h) => h.span,
        }
    }

    /// Every block the unit's code runs: a function's body, a handler's clauses and `finally`.
    fn bodies(&self) -> Vec<&'p Block> {
        match self {
            Owner::Fn(f) => vec![f.body],
            Owner::Handler(h) => (h.clauses.iter().map(|c| &c.body))
                .chain(h.finally.as_ref())
                .collect(),
        }
    }

    /// How a message names the unit.
    fn what(&self) -> String {
        match self {
            Owner::Fn(f) => format!("`{}`", f.name),
            Owner::Handler(h) => format!("handler `{}`", h.name),
        }
    }
}

impl<'p> Checker<'p> {
    /// R-UnusedCap at each capability parameter of `owner`, whose instances in the body check
    /// just made are `uids` (by parameter), that is unused: no capability position of its code
    /// names it where it is in scope (a perform's receiver, a capability argument, `destroy[c]`,
    /// `par[c]`, a closure's capture), the check supplied it to no destruction or canonical
    /// guard (`supplied`), and the signature does not name or need it (`needed`).
    pub(super) fn unused_caps(&mut self, owner: Owner<'p>, uids: &[usize]) {
        let prog = self.idx.program();
        let span = owner.span();
        if span.file == FileId::Prelude || prog.std_files.contains(&span.file) {
            return;
        }
        // A hole may be filled with a use of any capability in scope (W-Hole): judge none.
        if owner
            .bodies()
            .into_iter()
            .any(|b| has_hole(Child::Block(b)))
        {
            return;
        }
        // Nor of a unit that leaves a value unconsumed, whose fix may use one: destroying it.
        let within = |at: Span| {
            let holds =
                |b: &Block| b.span.file == at.file && b.span.lo <= at.lo && at.hi <= b.end.hi;
            owner.bodies().into_iter().any(holds)
        };
        if (self.diags.iter())
            .any(|d| matches!(d.rule, Rule::Linear | Rule::ExplicitDrop) && within(d.span))
        {
            return;
        }
        let mut named = HashSet::new();
        for b in owner.bodies() {
            caps_named(b, &mut named);
        }
        let caps = owner.caps();
        let public = matches!(&owner, Owner::Fn(f) if f.public);
        for (i, p) in caps.iter().enumerate() {
            if p.reserve {
                if !public {
                    let msg = format!(
                        "{} reserves `{}`, but only a `pub fn` may: it keeps a capability for callers it has not reached yet, and this one has none to keep it for",
                        owner.what(),
                        p.name
                    );
                    self.err(Rule::UnusedCap, p.span, msg);
                }
                continue;
            }
            // A parameter of no declared effect is W-Name's.
            let used = !self.idx.effect_decl(p.effect.as_str()).is_some()
                || named.contains(p.name.as_str())
                || uids.get(i).is_some_and(|u| self.supplied.contains(u))
                || self.needed(&owner, i);
            if used {
                continue;
            }
            let args: Vec<Ty> = p.effect_args.iter().map(|(t, _)| t.clone()).collect();
            let atom = SurfaceAtom(&p.effect, args.iter(), p.region.as_deref()).to_string();
            let what = owner.what();
            let msg = format!(
                "{what} takes capability `{}: {}` and never uses it: nothing in its code performs on it, supplies it or captures it, and its signature does not need it",
                p.name,
                fmt_effect(&p.effect, &args)
            );
            let surface = format!(
                "{what} declares `{atom}` and never uses it: nothing in its code performs on it, supplies it or captures it, and its signature does not need it"
            );
            if let Some(d) = self.err_blamed(Rule::UnusedCap, p.span, msg, Vec::new(), Blame::new())
            {
                self.diags[d].surface = Some(surface);
                self.diags[d].unused = Some((p.span, p.effect.clone()));
            }
        }
    }

    /// What a use of each reserved capability parameter of `caps` (scope 0 of `ctx`) could add
    /// to the body's effect: a perform of every op of its effect, at the kinds its signature
    /// admits, so the interface carries its edges, scheduling point, migration and aborts now
    /// and a later use changes none of them (R-UnusedCap clause 5).
    pub(super) fn reserved_eff(&self, ctx: &Ctx, caps: &[CapParam]) -> Eff {
        let mut eff = Eff::default();
        for (i, p) in caps.iter().enumerate().filter(|(_, p)| p.reserve) {
            let Some((_, Binding::Cap(c))) = ctx.scopes.first().and_then(|s| s.get(i)) else {
                continue;
            };
            let Some(e) = self.idx.effect_decl(&p.effect) else {
                continue;
            };
            for op in &e.ops {
                eff.join(self.op_eff(ctx, c, &op.name));
            }
        }
        eff
    }

    /// Whether the signature of `owner` needs its `i`th capability parameter whether or not its
    /// code uses it: another parameter's `inside(…)` bound or a type parameter's `drops {…}`
    /// names it; it is a trait bound on a type parameter, the canonical handler for that type
    /// (R-Canon clause 5), or an effect of such a bound's trait row (a provided method's row,
    /// R-Canon clause 2); a handler's `region c` serves its region; a handler of a trait effect
    /// takes it for the trait row (R-Canon clause 2); or it is the `Alloc` a handler's frames
    /// come from (R-FrameAlloc clauses 6, 8 and 11).
    fn needed(&self, owner: &Owner<'p>, i: usize) -> bool {
        let caps = owner.caps();
        let p = &caps[i];
        let inside = (caps.iter())
            .any(|c| (c.bound.inside.iter()).any(|n| matches!(n, Inside::Name(x) if *x == p.name)));
        let drops = (owner.tparams().iter())
            .filter_map(|tp| tp.bound.drops.as_ref())
            .any(|ds| ds.iter().any(|(c, _)| *c == p.name));
        // Those of a function that runs for another are the other's.
        let given = matches!(owner, Owner::Fn(f) if !self.idx.runs_for(f.name).is_empty());
        if inside || drops || given {
            return true;
        }
        let tparams: HashSet<&str> = (owner.tparams().iter())
            .map(|tp| tp.name.as_str())
            .collect();
        let trait_bound = |c: &CapParam| {
            self.idx.is_trait_effect(&c.effect)
                && (c.effect_args.first()).is_some_and(|(t, _)| mentions(t, &tparams))
        };
        let in_trait_row = (caps.iter())
            .filter(|c| trait_bound(c))
            .any(|c| self.idx.trait_row(&c.effect).contains(&p.effect.as_str()));
        if trait_bound(p) || in_trait_row {
            return true;
        }
        // A feature capability, or one of `Isa`, selects the instructions its holder is
        // compiled with, whether or not its code names it: a function's own instances, and
        // every instance given a handler instance holding it in its Δ_inst (R-UnusedCap clause
        // 3, systems.md §18.4).
        if (prelude::Feature::ALL.iter()).any(|f| self.idx.includes(&p.effect, f.effect()))
            || self.idx.includes(&p.effect, prelude::ISA)
        {
            return true;
        }
        match owner {
            Owner::Fn(_) => false,
            Owner::Handler(h) => {
                if h.attrs.region_from.as_deref() == Some(p.name.as_str())
                    || self.idx.is_trait_effect(&h.effect)
                {
                    return true;
                }
                self.idx.handler_frames(h).taken() == Some(i)
            }
        }
    }
}

/// Whether `t` names a type parameter of `tparams`.
fn mentions(t: &Ty, tparams: &HashSet<&str>) -> bool {
    match t {
        Ty::Param(n) => tparams.contains(n.as_str()),
        Ty::Named(n, ..) if tparams.contains(n.as_str()) => true,
        t => t.children().any(|c| mentions(c, tparams)),
    }
}

/// Whether `c` holds a typed hole.
fn has_hole(c: Child<'_>) -> bool {
    if let Child::Expr(e) = c
        && matches!(e.kind, ExprKind::Hole(..))
    {
        return true;
    }
    let mut found = false;
    c.children(|c| found |= has_hole(c));
    found
}

/// The capability names `b`'s capability positions use where no capability binder inside `b`
/// binds them: performs' and `par`'s capabilities and capability arguments, closures included
/// (a capture).
pub fn caps_named<'a>(b: &'a Block, out: &mut HashSet<&'a str>) {
    named_in(Child::Block(b), &mut Vec::new(), out);
}

fn named_in<'a>(c: Child<'a>, bound: &mut Vec<&'a str>, out: &mut HashSet<&'a str>) {
    let e = match c {
        Child::Block(_) => {
            c.children(|c| named_in(c, bound, out));
            return;
        }
        Child::Expr(e) => e,
    };
    let name = |n: &'a str, bound: &[&'a str], out: &mut HashSet<&'a str>| {
        if !bound.contains(&n) {
            out.insert(n);
        }
    };
    let args = |caps: &'a [CapArg], bound: &[&'a str], out: &mut HashSet<&'a str>| {
        for c in caps {
            if let CapArgKind::Name(n) = &c.kind {
                name(n, bound, out);
            }
        }
    };
    // A capability binder scopes over a block: what it is bound by is outside it.
    let inside =
        |names: &[&'a str], b: Child<'a>, bound: &mut Vec<&'a str>, out: &mut HashSet<&'a str>| {
            let depth = bound.len();
            bound.extend_from_slice(names);
            named_in(b, bound, out);
            bound.truncate(depth);
        };
    match &e.kind {
        ExprKind::Perform { cap, .. } | ExprKind::Par { cap, .. } => name(cap, bound, out),
        ExprKind::Call { caps, .. } | ExprKind::Deref(_, caps) => args(caps, bound, out),
        ExprKind::Destroy {
            caps: Some(caps), ..
        } => args(caps, bound, out),
        ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => {
            args(std::slice::from_ref(cap), bound, out)
        }
        ExprKind::With {
            cap,
            caps,
            args: vals,
            body,
            ..
        } => {
            args(caps, bound, out);
            for v in vals {
                named_in(Child::Expr(v), bound, out);
            }
            inside(&[cap.as_str()], Child::Block(body), bound, out);
            return;
        }
        ExprKind::WithCanon {
            cap, caps, body, ..
        } => {
            args(caps, bound, out);
            inside(&[cap.as_str()], Child::Block(body), bound, out);
            return;
        }
        ExprKind::Closure { caps, .. } => {
            let depth = bound.len();
            bound.extend(caps.iter().map(|c| c.name.as_str()));
            Child::Expr(e).children(|c| named_in(c, bound, out));
            bound.truncate(depth);
            return;
        }
        _ => {}
    }
    Child::Expr(e).children(|c| named_in(c, bound, out));
}
