//! R-NoReentry's pairs `p ↦ c`: code that may enter `p` was handed to an op of `c`, whose clause
//! may run it. A pair is of all that entering `p` runs (`CapInfo::runs`), never of the instance
//! alone: where `p` is a handler this code installs, what its clauses run was supplied by this
//! code's caller, who alone can tell it from `c`. Of `c` it is the instance alone: its clause
//! hands no op argument on to a capability it was given (clause 8).

use super::*;

/// Pairs (entered, receiving), by uid.
pub(super) type Pairs = VecSet<(usize, usize)>;

impl CapInfo {
    /// What entering this capability runs: what it enters and the backings of the owners its
    /// state holds, a stand-in for one this code does not see among them (`stand_ins`).
    pub(super) fn runs(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        self.entered().chain(self.backs.iter().copied())
    }
}

/// What a closure is handed to: a callee or an op, the capabilities it was given, what each
/// value it was handed beside closures reaches, and whether it may make an owner of the types
/// it hands the closure (`Checker::makes_owner`), beside those it was handed.
pub(super) struct Holder<'a> {
    pub(super) who: &'a str,
    pub(super) given: Vec<&'a CapInfo>,
    pub(super) values: Vec<&'a BTreeSet<usize>>,
    pub(super) makes: bool,
}

/// What each argument that is no closure reaches: a closure's captures are out of the code's
/// reach it is handed to.
pub(super) fn beside_closures<'a>(
    closures: &[Option<Rc<ClosureSig>>],
    origins: &'a [BTreeSet<usize>],
) -> Vec<&'a BTreeSet<usize>> {
    (closures.iter().zip(origins))
        .filter_map(|(c, o)| c.is_none().then_some(o))
        .collect()
}

impl Checker<'_> {
    /// Whether code with type parameters `tparams` may make a value its callback of type `t`
    /// takes that is, holds or borrows an owner: one its type says is, or of a type parameter
    /// a canonical handler of whose bound may make.
    pub(super) fn makes_owner(&self, t: &Ty, tparams: TParams<'_>) -> bool {
        let Ty::Fn(cb) = t else { return false };
        let makes = |effect: &str| {
            let e = self.idx.effect_decl(effect);
            e.is_none_or(|e| e.ops.iter().any(|o| self.lends_carrier(o)))
        };
        cb.params.iter().any(|t| {
            let mut names = Vec::new();
            super::tywalk::ty_params(t, &mut names);
            self.idx.carry(t).held
                || (names.iter().filter_map(|n| tp_lookup(tparams, n))).any(|tp| {
                    tp.bound.reflect.is_some() || tp.bound.canon.iter().any(|c| makes(&c.effect))
                })
        })
    }

    /// Whether performing op `o` may hand code what carries an owner: its result, or what it
    /// hands a callback, a capability an op of which does among it.
    fn lends_carrier(&self, o: &OpDecl) -> bool {
        let callback = |t: &Ty| match t {
            Ty::Fn(cb) => {
                let given = cb.caps.iter().flat_map(|c| &c.effect_args).map(|(t, _)| t);
                (cb.params.iter().chain(given)).any(|t| self.idx.may_carry(t))
            }
            _ => false,
        };
        self.idx.may_carry(&o.ret) || o.params.iter().any(|p| callback(&p.ty))
    }

    /// Whether code given a capability of `sig` may be lent an owner through it.
    fn lends_owner(&self, sig: &CapSig) -> bool {
        sig.args.iter().any(|t| self.idx.may_carry(t))
            || (self.idx.effect_decl(&sig.effect))
                .is_none_or(|e| e.ops.iter().any(|o| self.lends_carrier(o)))
    }

    /// Argument `a`, which reaches an op of `to`. A closure may not run what enters that
    /// capability. A callback parameter, or a closure capturing one, has captures only the
    /// caller knows, so the obligation moves to the caller (`Eff::reenter`).
    pub(super) fn reentry_arg(
        &mut self,
        ctx: &Ctx,
        eff: &mut Eff,
        (c, a): (Option<&ClosureSig>, &Expr),
        to: &CapInfo,
        (what, span): (&str, Span),
    ) {
        if let Some(c) = c {
            if c.enters(to.uid) {
                self.err(
                    Rule::NoReentry,
                    span,
                    format!("{what} may enter the clauses of the capability it is handed to (directly, or through another capability's clauses); the clause would re-enter its own capability"),
                );
            }
            // A capability parameter's Δ_inst is the caller's to check.
            let others = (c.eff.enters.iter().chain(&c.eff.backs))
                .filter(|&&x| x != to.uid && !ctx.is_stand_in(x));
            (eff.reenter_caps).extend(others.map(|&x| (x, to.uid)));
            eff.reenter
                .extend(c.opaque.iter().map(|o| (o.clone(), to.uid)));
            self.unseen_reentry(ctx, &c.eff.backs, to, (what, span));
        }
        let passed = ctx.callback_args(std::slice::from_ref(a));
        eff.reenter.extend(passed.into_iter().map(|g| (g, to.uid)));
    }

    /// The backings, among `backs`, of owners this code was handed, run where a clause of `to`
    /// holds its receiver: they meet that loan (R-Loan clause 12). Handler code reports only a
    /// field's owner: an op argument's was met by the perform that handed it, with this
    /// clause's Δ_inst holds (decision 2963).
    fn unseen_reentry<'b>(
        &mut self,
        ctx: &Ctx,
        backs: impl IntoIterator<Item = &'b usize>,
        to: &CapInfo,
        (what, span): (&str, Span),
    ) {
        for reached in self.stand_ins(ctx, backs, false) {
            let why = |how: &str| {
                format!(
                    "{what} runs the backing of an owner this code was handed, where a clause of the capability it is handed to holds its receiver, which {how}"
                )
            };
            let ours = ctx.holds_field(&reached);
            let hold = BTreeMap::from([(to.uid, to.excl())]);
            self.unseen_loan(ctx, (&hold, false, ours), &reached, &why, span);
        }
    }

    /// The pairs of a callee, a handler or drop glue, by index, where `got` is supplied for its
    /// capabilities (clause 7): judged, with `msg` naming the two, and returned as this code's
    /// own, which its caller judges in turn.
    pub(super) fn meet_reentry<'c>(
        &mut self,
        ctx: Option<&Ctx>,
        pairs: impl IntoIterator<Item = (usize, usize)>,
        got: impl Fn(usize) -> Option<&'c CapInfo>,
        msg: impl Fn(usize, usize) -> String,
        span: Span,
    ) -> Pairs {
        let mut out = Pairs::new();
        for (x, u) in pairs {
            let (Some(gx), Some(gu)) = (got(x), got(u)) else {
                continue;
            };
            if gx.runs().any(|e| e == gu.uid) {
                self.err(Rule::NoReentry, span, msg(x, u));
            }
            let seen = |e: &usize| ctx.is_none_or(|ctx| !ctx.is_stand_in(*e));
            out.extend(gx.runs().filter(seen).map(|e| (e, gu.uid)));
            if let Some(ctx) = ctx {
                let what = "code handed to an op of a capability supplied here";
                self.unseen_reentry(ctx, &*gx.backs, gu, (what, span));
            }
        }
        out
    }

    /// Closure `c`, handed to `to`: what `to` supplies for `c`'s own capability parameters, and
    /// the owners it hands it, it makes of what it was given itself, by handlers and owners of
    /// its own that no signature shows. So running one may run any of them, under the receiver
    /// of a capability `c` captures (clause 10) or a borrow of its state (R-Loan clause 12).
    pub(super) fn reentry_given(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &ClosureSig,
        mut to: Holder<'_>,
        span: Span,
        eff: &mut Eff,
    ) {
        let who = to.who;
        for u in c.param_receivers() {
            let runs = to.given.iter().flat_map(|g| g.runs());
            if runs.clone().any(|e| e == u) {
                let msg = format!(
                    "this closure hands an op of a capability it captures code that may enter one of its own parameters, and {who} is given the captured one, or one that enters it: what it supplies for the parameter may enter it, which would re-enter its clause"
                );
                self.err(Rule::NoReentry, span, msg);
            }
            let seen = runs.filter(|&e| e != u && !ctx.is_stand_in(e));
            eff.reenter_caps.extend(seen.map(|e| (e, u)));
            self.given_loan(ctx, flow, (u, false), &to, span, eff);
        }
        // One it neither makes nor was handed, an op of a capability lends it.
        if !to.makes && !c.param_backs.is_empty() {
            to.given.retain(|g| self.lends_owner(&g.sig));
        }
        for &(u, excl) in c.param_backs.iter().filter(|&&(u, _)| !c.own(u)) {
            let runs = to.given.iter().flat_map(|g| g.runs());
            if runs.clone().any(|e| e == u) {
                let msg = format!(
                    "this closure holds a loan of the state of a capability it captures where the backing of an owner it is handed runs, and {who} is given that capability, or one that enters it: the owner it hands the closure may be over it"
                );
                self.err_blamed(
                    Rule::Loan,
                    span,
                    msg,
                    Vec::new(),
                    vec![loan_mode(ctx, (u, excl))],
                );
            }
            let seen = runs.filter(|&e| e != u && !ctx.is_stand_in(e));
            eff.loans.over.extend(seen.map(|e| (u, e, excl)));
            self.given_loan(ctx, flow, (u, excl), &to, span, eff);
        }
    }

    /// `reentry_given` for the backings of the owners `to` was handed, by value or in the state
    /// of a capability it was given, against a loan of `u`. Handler code reports a field's
    /// owner alone against an exclusive receiver, as `unseen_reentry` does: the perform that
    /// handed it any other met this clause's Δ_inst holds.
    fn given_loan(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (u, excl): (usize, bool),
        to: &Holder<'_>,
        span: Span,
        eff: &mut Eff,
    ) {
        let lent = BTreeMap::from([(u, loan_mode(ctx, (u, excl)))]);
        let why = |how: &str| {
            format!(
                "this closure holds a loan of a capability it captures where the backing of an owner {} was handed may run, which {how}",
                to.who
            )
        };
        for &o in &to.values {
            let lent = (&lent, excl, excl || ctx.holds_field(&flow.reach(o)));
            self.backing_loan(ctx, flow, lent, o, &why, span, &mut eff.loans);
        }
        for g in &to.given {
            for reached in self.stand_ins(ctx, &*g.backs, false) {
                let lent = (&lent, excl, excl || ctx.holds_field(&reached));
                self.unseen_loan(ctx, lent, &reached, &why, span);
            }
        }
    }
}

/// Why a loan of capability `u`'s state, exclusive if `excl`, conflicts with entering it: its
/// receiver's mode, where that decides it.
fn loan_mode(ctx: &Ctx, (u, excl): (usize, bool)) -> Fact {
    let c = ctx.scoped_caps().find(|(_, c)| c.uid == u);
    c.filter(|_| !excl).map_or_else(fixed, |(_, c)| c.excl())
}

impl Ctx {
    /// Whether, in handler code, a value reaching `reached` is of an owner a field holds.
    fn holds_field(&self, reached: &BTreeSet<usize>) -> bool {
        !self.has_caller()
            && self
                .self_backs
                .iter()
                .flatten()
                .any(|n| reached.contains(n))
    }

    /// The loans held where the backing of an owner that an op of one of `caps` (each with its
    /// state) lent this code runs: of that capability, whose instance knows the backing.
    pub(super) fn lent_loans(
        &self,
        caps: impl IntoIterator<Item = (usize, usize)>,
    ) -> VecSet<(usize, usize, bool)> {
        let marks = self.nodes.marks.borrow();
        (caps.into_iter())
            .filter_map(|(u, state)| Some((u, marks.get(&state)?)))
            .flat_map(|(v, m)| m.backed_loans.iter().map(move |&(u, excl)| (u, v, excl)))
            .filter(|(u, v, _)| u != v)
            .collect()
    }
}

impl ClosureSig {
    /// Whether its body may enter instance `u`.
    pub(super) fn enters(&self, u: usize) -> bool {
        self.eff.enters.contains(&u) || self.eff.backs.contains(&u)
    }

    /// Whether what it does under a loan depends on what its holder makes of what it is given
    /// (`Checker::reentry_given`).
    pub(super) fn reads_holder(&self) -> bool {
        !self.param_backs.is_empty() || !self.param_receivers().is_empty()
    }

    fn own(&self, u: usize) -> bool {
        self.cap_param_uids.contains(&u)
    }

    /// Whether its body hands an op of one of its capability parameters code that may enter
    /// another, which its holder may supply the same instance for (clause 9): it is called by
    /// name.
    pub(super) fn reenters_params(&self) -> bool {
        (self.eff.reenter_caps.iter()).any(|&(x, u)| self.own(x) && self.own(u))
    }

    /// Whether it holds a loan of one of its capability parameters where the backing of an
    /// owner it is handed runs, which its holder may have made over that instance.
    pub(super) fn loans_params(&self) -> bool {
        self.param_backs.iter().any(|&(u, _)| self.own(u))
    }

    /// The capabilities it captures an op of which its body hands code that may enter one of
    /// its own parameters.
    fn param_receivers(&self) -> BTreeSet<usize> {
        (self.eff.reenter_caps.iter())
            .filter(|&&(x, u)| self.own(x) && !self.own(u))
            .map(|&(_, u)| u)
            .collect()
    }
}
