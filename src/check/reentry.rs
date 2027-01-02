//! R-NoReentry's loans (`LoanOf::Receiver`): a clause of `c` holds its receiver where code handed
//! to its op runs, so that code may not enter `c` where the two conflict. Recorded and judged as
//! every loan is (`Loans`, `edges/entering.rs`); here is what a perform records, and what a
//! closure handed on holds, or runs under, that only its holder decides.

use super::edges::Run;
use super::*;

impl CapInfo {
    /// What entering this capability runs: what it enters and the backings of the owners its
    /// state holds, a stand-in for one this code does not see among them (`stand_ins`).
    pub(super) fn runs(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        self.entered().chain(self.backs.iter().copied())
    }
    /// What entering it writes that a value may reach (`CapInfo::puts`): all but the allocator
    /// state of an owner, which no handle reaches (R-Owner clause 12).
    pub(super) fn reached_puts(&self) -> impl Iterator<Item = &Storage> {
        (self.puts.iter()).filter(|s| !matches!(s, Storage::Allocator(_)))
    }
}

/// What a closure is handed to: a callee or an op, the capabilities it was given, what each
/// value it was handed beside closures reaches, and whether it may make an owner of the types
/// it hands the closure (`Checker::makes_owner`), beside those it was handed.
pub(super) struct Holder<'a> {
    pub(super) who: &'a str,
    pub(super) given: Vec<&'a CapInfo>,
    /// Which of them it calls the closure with as they are, by the closure's own capability
    /// parameter (`CallbackSummary::given`).
    pub(super) own: Vec<(usize, &'a CapInfo)>,
    /// The closure's capability parameters it may supply a capability it makes itself for.
    pub(super) own_made: BTreeSet<usize>,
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

    /// Argument `a`, closure `c` if it is one, handed to an op of `to`: it runs where the
    /// clause holds `to`'s receiver, which conflicts whatever its mode if `any_mode`.
    pub(super) fn reentry_arg(
        &mut self,
        ctx: &Ctx,
        eff: &mut Eff,
        (c, a): (Option<&ClosureSig>, &Expr),
        (to, any_mode): (&CapInfo, bool),
        (what, span): (&str, Span),
    ) {
        let hold = Hold::new(LoanOf::Receiver, any_mode);
        let mut calls: BTreeSet<String> = ctx.callback_args(std::slice::from_ref(a));
        calls.extend(c.into_iter().flat_map(|c| c.unseen.iter().cloned()));
        let none = VecSet::default();
        let run = Run {
            enters: c.map_or(&none, |c| &c.eff.enters),
            backs: c.map_or(&none, |c| &c.eff.backs),
            calls,
        };
        let why = |does: &str| {
            format!("{what} runs inside that op's clause, which holds its receiver, and {does}")
        };
        let lent = (&to.receiver(), hold);
        self.held_over(ctx, lent, &run, &why, span, &mut eff.loans);
    }

    /// Closure `c`, handed to `to`, which calls it with capabilities and owners the code around
    /// it cannot name. A loan `c` holds of one of its own capability parameters is of what `to`
    /// calls it with there: a capability `to` was given, which its summary names, or one it makes
    /// itself of any it was given, by handlers and owners of its own that no signature shows. A
    /// receiver of one it makes is of no instance this code names. And where `c` holds a loan of
    /// a capability it captures and enters one of its own, or runs the backing of an owner it is
    /// handed, any of what `to` was given may run (R-Loan clause 31).
    pub(super) fn handed_on(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &ClosureSig,
        mut to: Holder<'_>,
        span: Span,
        eff: &mut Eff,
    ) {
        let who = to.who;
        for (i, &own) in c.cap_param_uids.iter().enumerate() {
            let named = || to.own.iter().filter(|(j, _)| *j == i).map(|(_, g)| *g);
            let makes = to.own_made.contains(&i);
            for (n, k, _) in c.own_given.iter().filter(|(_, _, u)| *u == own) {
                (eff.given).extend(named().map(|g| (n.clone(), *k, Some(g.uid))));
                if makes {
                    eff.given.insert((n.clone(), *k, None));
                }
            }
            let none = VecSet::default();
            for hold in c.own_holds(own) {
                let why = |does: &str| {
                    format!(
                        "this closure holds {} one of its capability parameters where it {does}, and {who} may call it with that instance, or one made over it, there",
                        hold.what()
                    )
                };
                let run = Run {
                    enters: &none,
                    backs: &(c.eff.loans.caps.iter())
                        .filter(|&&(u, x, h)| u == own && h == hold && !c.own(x))
                        .map(|&(_, x, _)| x)
                        .collect(),
                    calls: (c.eff.loans.calls.iter())
                        .filter(|(u, _, h)| *u == own && *h == hold)
                        .filter_map(|(_, s, _)| match s {
                            LoanSite::Callback(n) => Some(n.clone()),
                            LoanSite::Backing(_) => None,
                        })
                        .collect(),
                };
                let mut loans: Vec<_> = named().map(|g| (hold.lent(g), hold)).collect();
                if makes && hold.of != LoanOf::Receiver {
                    let all = to.given.iter().flat_map(|g| CapInfo::lent(g)).collect();
                    loans.push((all, hold.at_backing()));
                }
                let unseen = c
                    .own_backs
                    .iter()
                    .filter(|(u, h, _)| *u == own && *h == hold);
                let unseen: Vec<BTreeSet<usize>> =
                    unseen.map(|&(_, _, n)| BTreeSet::from([n])).collect();
                for (lent, hold) in loans {
                    self.held_over(ctx, (&lent, hold), &run, &why, span, &mut eff.loans);
                    for reached in &unseen {
                        let ours = ctx.meets_unseen(hold, reached);
                        let why = |how: &str| {
                            why(&format!(
                                "runs the backing of an owner this code was handed, which {how}"
                            ))
                        };
                        self.unseen_loan(ctx, (&lent, hold, ours), reached, &why, span);
                    }
                }
            }
        }
        let held = (c.eff.loans.caps.iter())
            .filter(|&&(u, x, _)| c.own(x) && !c.own(u))
            .map(|&(u, _, h)| (u, h));
        let backs = (c.param_backs.iter())
            .filter(|&&(u, _)| !c.own(u))
            .map(|&(u, h)| (u, h.at_backing()));
        let loans: [(&str, BTreeSet<(usize, Hold)>); 2] = [
            (
                "enters one of its own capability parameters",
                held.collect(),
            ),
            ("runs the backing of an owner it is handed", backs.collect()),
        ];
        for (under, loans) in loans {
            for (u, hold) in loans {
                let lent = BTreeMap::from([(u, loan_mode(ctx, u))]);
                let why = |how: &str| {
                    format!(
                        "this closure holds {} a capability it captures where it {under}, and what {who} supplies there may be made over what it was given, which {how}",
                        hold.what()
                    )
                };
                self.given_loan(ctx, flow, (&lent, hold), &to, &why, span, eff);
            }
            // An owner it neither makes nor was handed, an op of a capability lends it.
            if !to.makes {
                to.given.retain(|g| self.lends_owner(&g.sig));
            }
        }
    }

    /// `handed_on` for a loan `hold` of the instances `lent`: `to` may run any capability it was
    /// given there, and the backing of any owner it was handed, by value or in the state of
    /// one. Handler code reports a field's owner alone, unless the loan conflicts in any mode:
    /// the perform that handed it any other met this clause's Δ_inst holds.
    #[allow(clippy::too_many_arguments)]
    fn given_loan(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (lent, hold): (&BTreeMap<usize, Fact>, Hold),
        to: &Holder<'_>,
        why: &dyn Fn(&str) -> String,
        span: Span,
        eff: &mut Eff,
    ) {
        let none = VecSet::default();
        for g in &to.given {
            let run = Run {
                enters: &g.runs().collect(),
                backs: &none,
                calls: BTreeSet::new(),
            };
            self.held_over(ctx, (lent, hold), &run, why, span, &mut eff.loans);
        }
        let ours = |reached: &BTreeSet<usize>| {
            ctx.meets_unseen(hold, reached) && { hold.any_mode || ctx.holds_field(reached) }
        };
        for &o in &to.values {
            let loan = (lent, hold, ours(&flow.reach(o)));
            self.backing_loan(ctx, flow, loan, o, why, span, &mut eff.loans);
        }
        for g in &to.given {
            for reached in self.stand_ins(ctx, &*g.backs, false) {
                let loan = (lent, hold, ours(&reached));
                self.unseen_loan(ctx, loan, &reached, why, span);
            }
        }
    }
}

/// The receiver mode of capability `u` as a loan of it conflicts (`CapInfo::excl`): always, for
/// an instance no capability in scope is.
fn loan_mode(ctx: &Ctx, u: usize) -> Fact {
    let c = ctx.scoped_caps().find(|(_, c)| c.uid == u);
    c.map_or_else(fixed, |(_, c)| c.excl())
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

    /// Whether handler code reports that a backing it cannot see, of the owner a value reaching
    /// `reached` holds, runs under `hold`: of an op argument's, the perform that handed it met
    /// the receivers this clause's Δ_inst holds (decision 2963).
    pub(super) fn meets_unseen(&self, hold: Hold, reached: &BTreeSet<usize>) -> bool {
        hold.of != LoanOf::Receiver || self.holds_field(reached)
    }

    /// The instances of `lent` that come from outside this code (`outside`).
    pub(super) fn outside_lent(&self, lent: &BTreeMap<usize, Fact>) -> BTreeMap<usize, Fact> {
        let outside = self.outside_uids();
        (lent.iter())
            .filter(|(u, _)| outside.contains(u))
            .map(|(u, f)| (*u, f.clone()))
            .collect()
    }

    /// The loans held where the backing of an owner that an op of one of `caps` (each with its
    /// state) lent this code runs: of that capability, whose instance knows the backing.
    pub(super) fn lent_loans(
        &self,
        caps: impl IntoIterator<Item = (usize, usize)>,
    ) -> VecSet<(usize, usize, Hold)> {
        let marks = self.nodes.marks.borrow();
        (caps.into_iter())
            .filter_map(|(u, state)| Some((u, marks.get(&state)?)))
            .flat_map(|(v, m)| {
                m.backed_loans
                    .iter()
                    .map(move |&(u, h)| (u, v, h.at_backing()))
            })
            .filter(|(u, v, _)| u != v)
            .collect()
    }
}

impl ClosureSig {
    /// Whether what it does under a loan depends on what its holder makes of what it is given
    /// (`Checker::handed_on`).
    pub(super) fn reads_holder(&self) -> bool {
        !self.param_backs.is_empty()
            || !self.own_backs.is_empty()
            || !self.own_given.is_empty()
            || self.holds_own()
            || (self.eff.loans.caps.iter()).any(|&(u, x, _)| self.own(x) && !self.own(u))
    }

    fn own(&self, u: usize) -> bool {
        self.cap_param_uids.contains(&u)
    }

    /// The kinds of loan it holds of its capability parameter `own` where it enters what it
    /// captures, calls a callback it captures or runs a backing it cannot see.
    fn own_holds(&self, own: usize) -> BTreeSet<Hold> {
        let caps = self.eff.loans.caps.iter().map(|&(u, _, h)| (u, h));
        let calls = self.eff.loans.calls.iter().map(|&(u, _, h)| (u, h));
        let backs = self.own_backs.iter().map(|&(u, h, _)| (u, h));
        (caps.chain(calls).chain(backs))
            .filter(|(u, _)| *u == own)
            .map(|(_, h)| h)
            .collect()
    }

    /// Whether it holds any loan of one of its capability parameters that its holder decides
    /// (`Checker::handed_on`).
    pub(super) fn holds_own(&self) -> bool {
        (self.cap_param_uids.iter()).any(|&u| !self.own_holds(u).is_empty())
    }

    /// Whether one of those is a borrow of its state.
    pub(super) fn lends_own(&self) -> bool {
        let borrow = |&u: &usize| self.own_holds(u).iter().any(|h| h.of != LoanOf::Receiver);
        self.cap_param_uids.iter().any(borrow)
    }

    /// Whether it holds a loan, a `receiver` or another, of one of its capability parameters
    /// where it enters another: its holder may supply one instance for both, so it is called by
    /// name alone.
    pub(super) fn pairs_own(&self, receiver: bool) -> bool {
        (self.eff.loans.caps.iter())
            .any(|&(u, x, h)| self.own(u) && self.own(x) && (h.of == LoanOf::Receiver) == receiver)
    }

    /// Whether it holds a loan of one of its capability parameters where the backing of an
    /// owner it is handed runs, which its holder may have made over that instance.
    pub(super) fn loans_params(&self) -> bool {
        self.param_backs.iter().any(|&(u, _)| self.own(u))
    }
}
