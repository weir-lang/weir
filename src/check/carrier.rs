//! What a value carries that runs code, and how a restricting extent holds it (R-BoundSupply
//! clauses 2, 4, 7): one judgement, the type's half (`Index::carry`, over `carrier_shape`) and the
//! value's (`Checker::carried`), and the one admission every extent makes of what it is handed
//! (`Checker::enter_extent`).

use super::*;
use crate::bound::{Bound, Names};
use crate::syntax::Ground;

/// What a value holding some origins carries here (R-BoundSupply clause 2), the value's half of
/// the one judgement every use of it reads: the backings in view of the owners and `Slots` tables
/// it is, holds or borrows, by identity, and what it carries that this code does not see.
pub(super) struct Carried<'c> {
    pub(super) known: Vec<&'c CapInfo>,
    pub(super) unseen: Option<OutOfView>,
}

/// What a value carries that this code does not see (R-Owner clause 7, R-Unseen clause 1;
/// R-BoundSupply clause 4), decided per owner or table the value reaches.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OutOfView {
    /// What this code was handed (`backing_handed`: a parameter's or op argument's referent, a
    /// field's stand-in in handler code, `*self` in drop glue): its caller's backing, whatever
    /// backings in view the value also reaches, held as clause 4's stand-in.
    Handed,
    /// What reaches no capability in scope (`owner_tokens`: no backing in view, no instance whose
    /// Δ_inst may have made it): from outside too (an `R`'s value, raw storage).
    Untracked,
}

impl Carried<'_> {
    /// Whether a use of what it carries is charged as an owner's use out of view (R-Owner clause
    /// 7, `owner_charge`): no backing of it is in view, or it brings one this code does not see.
    pub(super) fn charged(&self) -> bool {
        self.known.is_empty() || self.unseen.is_some()
    }
    /// Whether it brings what this code's caller handed it (clause 4).
    pub(super) fn brought(&self) -> bool {
        self.unseen == Some(OutOfView::Handed)
    }
}

/// One thing a restricting extent holds (`Checker::enter_extent`): a capability it is handed or
/// runs, or, a report each, what this code was handed and does not see, with who charges its use.
pub(super) enum Held<'c> {
    Cap(Handed<'c>),
    /// What this code was handed and does not see (clause 4): an owner's backing behind a
    /// stand-in, or the glue of a type parameter's values (R-NoAmbient clause 3).
    Unseen(String, ChargedBy),
}

/// Who charges the use of what a value handed to an extent's code carries (R-Owner clause 7),
/// the judgement's answer for the type that code sees the value at (`Checker::charged_by`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ChargedBy {
    /// The extent's code, which sees every owner the value may carry (`Carry::held`) and charges
    /// its use out of view: held only where the bound admits that charge, which is otherwise
    /// R-Residual's there.
    Extent,
    /// The code instantiating it, where a backing may reach the extent's code through a type
    /// parameter or `R` (`Carry::generic`), or a glue it runs: held whatever the bound's names
    /// admit.
    Instantiator,
}

impl Checker<'_> {
    /// What a value holding `origins` carries here (`Carried`): the backings in view of the owners
    /// and tables it is, holds or borrows (R-Owner clause 9), and whether it brings one this code
    /// does not see, handed by its caller (`backing_handed`) or reaching no capability in scope.
    pub(super) fn carried<'c>(
        &self,
        ctx: &'c Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> Carried<'c> {
        let unseen = match self.backing_handed(ctx, flow, origins) {
            true => Some(OutOfView::Handed),
            false => (ctx.owner_tokens(flow, origins).is_empty()).then_some(OutOfView::Untracked),
        };
        Carried {
            known: ctx.backings(flow, origins),
            unseen,
        }
    }

    /// Whether a value holding `origins` reaches an owner this code was handed, whose backing
    /// its caller supplied: a parameter's referent, a field of its handler's state, or the state
    /// of a handed capability whose op lends out what may carry (`LocalInfo::lent`), each of a
    /// type that may carry (`may_carry`, any borrow deep).
    fn backing_handed(&self, ctx: &Ctx, flow: &Flow, origins: &BTreeSet<usize>) -> bool {
        (flow.reach(origins).into_iter())
            .any(|n| self.owner_handed(ctx, n) || !ctx.locals[n].lent().is_empty())
    }

    /// The same of node `n` by itself, but for what the op of a handed capability lent out.
    pub(super) fn owner_handed(&self, ctx: &Ctx, n: usize) -> bool {
        if ctx.self_deps == Some(n) {
            return (ctx.self_ty.as_ref()).is_some_and(|t| self.idx.may_carry(t));
        }
        let l = &ctx.locals[n];
        ctx.self_backs.contains(&Some(n))
            || (l.kind == LocalKind::Referent && self.idx.may_carry(l.ty()))
    }

    /// What an extent whose code has effect `backs` runs that this code was handed and does not
    /// see (R-Owner clause 7, R-BoundSupply clause 4), the one test of every extent that
    /// restricts what runs in it (a `within` block, a closure under an envelope, a `terminal`
    /// clause): a stand-in among `backs` (`NodeFacts::unseen`) that brings what this code's
    /// caller handed it (`Carried::brought`).
    pub(super) fn unseen_run(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        backs: &VecSet<usize>,
    ) -> Option<&'static str> {
        (backs.iter())
            .filter_map(|u| ctx.nodes.unseen.borrow().get(u).map(|s| s.nodes.clone()))
            .any(|n| self.backing_handed(ctx, flow, &n))
            .then_some("the backing of an owner")
    }

    /// Who charges the use of what a value carries in code that sees it at declared type `ty`
    /// (`ChargedBy`): that code where the type holds an owner and names no type parameter, so
    /// every owner the value may carry is one it sees and charges (R-Owner clause 7); else its
    /// instantiating code. A callee's summary says it enters an argument's backings, not through
    /// which part of the type, so a type naming a type parameter is the instantiating code's
    /// whole, whatever that parameter is instantiated with (decision 11387).
    pub(super) fn charged_by(&self, ty: &Ty) -> ChargedBy {
        let c = self.idx.carry(ty);
        match c.held && !c.generic {
            true => ChargedBy::Extent,
            false => ChargedBy::Instantiator,
        }
    }

    /// Whether code destroying values of the type parameters `destroys` enters what a value of
    /// declared type `ty` carries: `ty` names one of them that `targs` instantiates with a type
    /// that may carry, or does not instantiate (decisions 715, 11387).
    pub(super) fn destroys_carried(
        &self,
        ty: &Ty,
        destroys: &BTreeSet<String>,
        targs: &[(&str, &Ty)],
    ) -> bool {
        let mut names = Vec::new();
        ty_params(ty, &mut names);
        (names.iter()).filter(|n| destroys.contains(*n)).any(|n| {
            (targs.iter().find(|(p, _)| p == n)).is_none_or(|(_, t)| self.idx.may_carry(t))
        })
    }

    /// The one admission of a restricting extent (`Extent`), entered at `ext.at`: each thing it
    /// holds is tested by itself (R-BoundSupply clauses 4, 7). A capability it charges where it
    /// uses it (`Run::Charged`) by its closed clause row, unless the bound excludes the atom it
    /// is charged as (`Handed::charge`), which the extent's residual holds (R-Residual); one it
    /// runs charging nothing for it by its atom and clause row; one its code charges as an
    /// owner's use out of view (`Run::OwnerUse`, `ChargedBy::Extent`) only where the bound admits
    /// that charge, else R-Residual's too. What this code was handed and does not see only where
    /// this code is a function itself bounded within the bound, whose callers hold it
    /// (`bounded_within`), and never in a handler's clause (a `terminal` one), which no caller
    /// bounds.
    pub(super) fn enter_extent(&mut self, ext: &Extent<'_>, held: Vec<Held<'_>>) {
        // A bound whose names and ground admit every row admits whatever a stand-in brings, as
        // it admits every capability's row in view: a stand-in brings no A or S edge, its backing
        // running `tail` ops (R-Owner clause 6, `Free`'s declaration, R-Conform clauses 1-2), its
        // glue ambient atoms (R-BoundSupply clause 2).
        let within =
            within_ignoring_edges(&Bound::UNBOUNDED, ext.bound) || self.bounded_within(ext.bound);
        // `Free` is the least a use of an owner out of view charges (R-Owner clause 7): `Alloc`,
        // charged for any other use, holds it.
        let owner_use = ext
            .bound
            .admits(Charge::Effect(Role::Free.effect()), &self.idx);
        for h in held {
            let h = match h {
                Held::Cap(h) => h,
                Held::Unseen(..) if within => continue,
                Held::Unseen(_, ChargedBy::Extent) if !owner_use => continue,
                Held::Unseen(msg, _) => {
                    self.err_noted(ext.rule, ext.at, msg, (ext.notes)());
                    continue;
                }
            };
            let atom = h.sig.atom();
            let bad = match h.run {
                Run::Charged if !self.row_outside([&h.charge], ext.bound).is_empty() => continue,
                Run::Charged => self.row_outside(&h.sig.row, ext.bound),
                Run::OwnerUse if !owner_use => continue,
                Run::Uncharged | Run::OwnerUse => {
                    self.row_outside([&atom].into_iter().chain(&h.sig.row), ext.bound)
                }
            };
            if bad.is_empty() {
                continue;
            }
            let msg = (h.say)(&bad, bad.contains(&atom));
            let blame = h.why.into_iter().collect();
            self.err_blamed(ext.rule, ext.at, msg, (ext.notes)(), blame);
        }
    }

    /// Whether the function being checked is bounded within `allowed` (`bound::Bound::within`):
    /// its own call sites hold what it hands on to `allowed` (R-Residual clause 3,
    /// R-BoundSupply clause 4).
    pub(super) fn bounded_within(&self, allowed: &Bound) -> bool {
        let mine = match self.checking {
            Some(Unit::Fn(n)) => self.idx.fn_bound(n),
            _ => None,
        };
        mine.is_some_and(|b| b.within(allowed))
    }

    /// The atoms of row `row` outside bound `bound` (`bound::Bound::admits`), as wherever the
    /// bound bounds code.
    pub(super) fn row_outside<'r>(
        &self,
        row: impl IntoIterator<Item = &'r Atom>,
        bound: &Bound,
    ) -> Vec<Atom> {
        (row.into_iter())
            .filter(|x| !bound_admits(bound, x, &self.idx))
            .cloned()
            .collect()
    }
}

/// A restricting extent as its entry holds what it runs (R-BoundSupply clause 1): a call of a
/// function `with B`, a `within B` block, a closure supplied under a bound or an envelope and
/// each call of it, a `terminal` clause and a halting perform's closure arguments.
pub(super) struct Extent<'b> {
    pub(super) bound: &'b Bound,
    pub(super) at: Span,
    pub(super) notes: &'b dyn Fn() -> Vec<Note>,
    /// The rule reporting what it holds: R-BoundSupply, or R-Conform for the termination
    /// restriction (clause 6).
    pub(super) rule: Rule,
}

impl<'b> Extent<'b> {
    /// An extent bounded by `bound`, entered at `at` (R-BoundSupply).
    pub(super) fn bounded(bound: &'b Bound, at: Span, notes: &'b dyn Fn() -> Vec<Note>) -> Self {
        Extent {
            bound,
            at,
            notes,
            rule: Rule::BoundSupply,
        }
    }

    /// The termination restriction (R-Conform clause 6): bounded without `diverge`, where a
    /// halting op's closure arguments run, which a function bounded so holds for its callers,
    /// and in a `terminal` clause, which no caller bounds (`enter_extent`).
    pub(super) fn terminates(at: Span) -> Self {
        Extent {
            bound: &TERMINATES,
            at,
            notes: &Vec::new,
            rule: Rule::Conform,
        }
    }
}
/// What a `terminal` clause's restriction excludes of what its callers hold (R-Conform clause
/// 6): `diverge`. Code bounded within it has its callers hold the backings of the owners it was
/// handed against it (R-BoundSupply clause 4); the clause's edges are its own check's.
pub(super) const TERMINATES: Bound = Bound {
    names: Names::Any,
    ground: Ground::of(&[GroundAtom::Diverge]).complement(),
    edges: Edges::ALL,
};

/// A capability a bounded extent is handed from outside it (R-BoundSupply clause 2), as
/// `Checker::hold_handed` holds it.
pub(super) struct Handed<'c> {
    pub(super) sig: &'c CapSig,
    pub(super) run: Run,
    /// The atom the extent's code is charged for it where it runs `Run::Charged`, which the bound
    /// must admit for its row to be held here: its own, or, supplied for a parameter of a
    /// narrower effect, that parameter's (an `Alloc` supplied for an `f: Free`, R-Residual
    /// clause 1).
    pub(super) charge: Atom,
    /// What a failure needs (R-Bound), or `None`: fixed and unnamed.
    pub(super) why: Option<Fact>,
    /// The report, given the atoms outside the bound and whether its own atom is among them.
    pub(super) say: Say<'c>,
}

/// A `Handed`'s report.
pub(super) type Say<'c> = Box<dyn Fn(&[Atom], bool) -> String + 'c>;

/// How an extent runs a capability it is handed (R-BoundSupply clause 7).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Run {
    /// Where the extent charges its atom (supplied, used, captured): a bound excluding the atom
    /// is R-Residual's, so only its clause row is held here.
    Charged,
    /// With no charge (a backing in view): its atom is held here too.
    Uncharged,
    /// A backing in view that the extent's code charges as an owner's use out of view (a value
    /// argument's, at a bounded callee): held as `Uncharged` where the bound admits that charge,
    /// else R-Residual's at that code.
    OwnerUse,
}
