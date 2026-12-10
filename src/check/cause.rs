//! The cause vocabulary (R-Bound): what a failing fact depends on (`Cause`, `Fact`, `Blame`),
//! a component of a capability bound (`Narrowing`), a migration (`Via`), and a component of a
//! handler's answer bound or resume envelope (`IfaceStep`). Plain data below `diag`, which
//! carries blame, and `eff`, which reads it against signatures.

use super::*;

/// One component of a handler's answer bound or resume envelope at a required value (R-Bound).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum IfaceStep {
    /// The resumed body takes none of these edges past the `with`.
    ResumeWithout(Edges),
    ResumeNoMigrate,
    /// A clause's frame stays on its thread past `resume`: no migration, and a token that
    /// stays on one thread.
    ResumePinned,
    ResumeTerminates,
    AnswerDestruct,
    AnswerForget,
    AnswerCopy,
    AnswerPortable,
    AnswerQuiet,
}

impl IfaceStep {
    pub(super) fn is_resume(self) -> bool {
        matches!(
            self,
            IfaceStep::ResumeWithout(_)
                | IfaceStep::ResumeNoMigrate
                | IfaceStep::ResumePinned
                | IfaceStep::ResumeTerminates
        )
    }
    pub(super) fn is_answer(self) -> bool {
        !self.is_resume()
    }
    /// `(answer, resume)` narrowed by this step; `None` when it changes neither.
    pub(super) fn apply(self, (k, r): (AnswerKind, ResumeEnv)) -> Option<(AnswerKind, ResumeEnv)> {
        let (mut k2, mut r2) = (k, r);
        match self {
            IfaceStep::ResumeWithout(e) => r2.edges = r.edges.minus(e),
            IfaceStep::ResumeNoMigrate => r2.migrates = false,
            IfaceStep::ResumePinned => {
                r2.migrates = false;
                r2.pinned = true;
            }
            IfaceStep::ResumeTerminates => r2.diverges = false,
            IfaceStep::AnswerDestruct if k.destr == Destr::Linear => k2.destr = Destr::Destruct,
            IfaceStep::AnswerForget => k2.destr = Destr::Forget,
            IfaceStep::AnswerCopy => {
                k2.copy = true;
                k2.destr = Destr::Forget;
                k2.quiet = true;
            }
            IfaceStep::AnswerPortable => k2.portable = true,
            IfaceStep::AnswerQuiet => k2.quiet = true,
            IfaceStep::AnswerDestruct => {}
        }
        (k2 != k || r2 != r).then_some((k2, r2))
    }
}

impl fmt::Display for IfaceStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IfaceStep::ResumeWithout(e) => {
                write!(f, "a resumed body takes no {e} edge past the `with`")
            }
            IfaceStep::ResumeNoMigrate => f.write_str("a resumed body never migrates the task"),
            IfaceStep::ResumePinned => f.write_str(
                "a clause returns from `resume` on the thread it was entered on (its token stays on one thread)",
            ),
            IfaceStep::ResumeTerminates => f.write_str("a resumed body never diverges"),
            IfaceStep::AnswerDestruct => f.write_str("the `with`'s type is not linear"),
            IfaceStep::AnswerForget => f.write_str("the `with`'s type needs no destruction"),
            IfaceStep::AnswerCopy => f.write_str("the `with`'s type is copy"),
            IfaceStep::AnswerPortable => f.write_str("the `with`'s type is portable"),
            IfaceStep::AnswerQuiet => {
                f.write_str("destroying a value of the `with`'s type performs nothing")
            }
        }
    }
}

/// What a resumed continuation may do through capabilities outside its `with` (R-Bound).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ResumeEnv {
    pub(super) edges: Edges,
    pub(super) migrates: bool,
    /// A clause keeps a value across `resume` that may not move to another thread, so it must
    /// return from `resume` on the thread it was entered on (no migration, and its token stays
    /// on one thread: one entered from another thread returns on the `with`'s; R-ShareCap).
    pub(super) pinned: bool,
    /// The resumed body may diverge, which a `terminal` clause resuming it may not (R-Conform).
    pub(super) diverges: bool,
}

impl ResumeEnv {
    pub(super) const TOP: ResumeEnv = ResumeEnv {
        edges: Edges::ALL,
        migrates: true,
        pinned: false,
        diverges: true,
    };
}

/// A fact no bound narrows.
pub(super) fn fixed() -> Fact {
    Fact::from([Cause::Fixed])
}

/// What a failing fact depends on (R-Bound): a component of capability `uid` that, narrowed,
/// removes it; a migration of `uid`, which `any` removes; the same of a handler's answer bound or
/// resume envelope; or nothing. In a summary, `uid` is a capability parameter's index.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Cause {
    Cap(usize, Narrowing),
    Moves(usize, Via),
    Iface(IfaceStep),
    Fixed,
}

/// Which migration of a capability a fact needs (`any` covers all four); a call keeps the fact
/// only if the supplied capability has it (`CapSig::has_migration`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Via {
    /// An S edge under a migrating handler (`CapSig::migrates`).
    Resume,
    /// The op's clause holds a borrow argument's referent across a migration.
    HoldsArgs(String),
    /// The op's clause holds what may not move while it runs a callback argument.
    PinsArgs(String),
    /// The op's clause may move the task on the path of an abort out of its callback argument,
    /// whose value it cannot see.
    AbortsArgs(String),
}

/// A fact holds when one of its causes does: narrowing every cause removes it.
pub(super) type Fact = VecSet<Cause>;

/// The facts one failure needs together (removing any removes it); none for a body diagnostic.
pub(super) type Blame = Vec<Fact>;

/// `fact`, or `Fixed` when nothing was recorded for a fact that holds.
pub(super) fn held(fact: &Fact) -> Fact {
    if fact.is_empty() {
        fixed()
    } else {
        fact.clone()
    }
}

/// One component of a capability bound at a value (R-Bound): an op's kind, an attribute, the
/// row, or one name of `inside`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Narrowing {
    /// The op's clause is this kind or stricter.
    Kind(String, Kind),
    Attr(BoundAttr),
    /// The clause row is within this one.
    Row(BTreeSet<Atom>),
    /// The supplied capability's `with` is inside this one's lifetime.
    Inside(Inside),
}

/// Which component a `Narrowing` constrains (`terminates` is a row value).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Slot<'a> {
    Kind(&'a str),
    Attr(BoundAttr),
    Row,
    Inside(&'a Inside),
}

impl Narrowing {
    pub(super) fn slot(&self) -> Slot<'_> {
        match self {
            Narrowing::Kind(op, _) => Slot::Kind(op),
            Narrowing::Attr(BoundAttr::Terminates) | Narrowing::Row(_) => Slot::Row,
            Narrowing::Attr(a) => Slot::Attr(*a),
            Narrowing::Inside(x) => Slot::Inside(x),
        }
    }
    /// The component as a requirement on capability `cap`: `` `a.alloc: tail` ``.
    pub(super) fn on(&self, cap: &str) -> String {
        match self {
            Narrowing::Kind(op, k) => format!("`{cap}.{op}: {k}`"),
            Narrowing::Attr(a) => format!("`{cap}: {}`", a.keyword()),
            Narrowing::Row(r) => {
                let r: Vec<String> = r.iter().map(Atom::to_string).collect();
                format!("`{cap}: row {{{}}}`", r.join(", "))
            }
            Narrowing::Inside(x) => format!("`{cap}: inside({x})`"),
        }
    }
}

/// Per effect, an op whose undeclared kind in a `pub` bound is stricter than the declared
/// one (decision 141): an undeclared `Panic` aborts, as the root's does (design §5.4).
const PUB_KINDS: [(&str, &str, Kind); 1] = [("Panic", "panic", Kind::Terminal)];

/// What a `pub` function's bound on `p` assumes where it declares nothing (decision 140): no
/// migration (`any`) unless `migrates`, same-thread dispatch (`local`) unless `cross`, and the
/// kinds of `PUB_KINDS`.
pub(super) fn pub_defaults(p: &CapParam) -> Vec<Narrowing> {
    let attrs = (BoundOptIn::ALL.into_iter())
        .filter(|o| !p.bound.opt_in.contains(o))
        .map(|o| Narrowing::Attr(o.instead_of()));
    let kinds = (PUB_KINDS.iter())
        .filter(|(e, op, _)| p.effect == *e && !p.bound.kinds.iter().any(|(o, _)| o == op))
        .map(|(_, op, k)| Narrowing::Kind(op.to_string(), *k));
    attrs.chain(kinds).collect()
}

/// How a caller admits a capability that misses component `n` of `pub` parameter `p`'s bound,
/// when the component is a `pub` default rather than written.
pub(super) fn pub_default_hint(p: &CapParam, n: &Narrowing) -> Option<String> {
    if p.bound.attrs.iter().any(|a| Narrowing::Attr(*a) == *n) || !pub_defaults(p).contains(n) {
        return None;
    }
    Some(match n {
        Narrowing::Attr(a) => {
            let o = BoundOptIn::ALL.into_iter().find(|o| o.instead_of() == *a)?;
            format!(
                "the `pub` default; `{}` may declare `{}`",
                p.name,
                o.keyword()
            )
        }
        Narrowing::Kind(op, k) => format!(
            "the `pub` default; install a `{k}` handler around the call (`PanicIsFatal`), or `{}` may declare a more permissive `{op}`",
            p.name
        ),
        _ => return None,
    })
}

/// Bound `b` with `pub` default `n` written out at its widest (a `pub` function's fix when a
/// caller relies on its being undeclared): the op at its declared kind `declared`, or the
/// opt-in that replaces the attribute.
pub(super) fn widen(b: &mut BoundDecl, n: &Narrowing, declared: Option<Kind>) {
    match n {
        Narrowing::Kind(op, _) => {
            if let Some(k) = declared {
                declare(b, &Narrowing::Kind(op.clone(), k));
            }
        }
        Narrowing::Attr(a) => {
            for o in BoundOptIn::ALL.into_iter().filter(|o| o.instead_of() == *a) {
                if !b.opt_in.contains(&o) {
                    b.opt_in.push(o);
                }
            }
        }
        Narrowing::Row(_) | Narrowing::Inside(_) => {}
    }
}

/// Bound `b` with component `n` written into it (R-Bound's `pub` fix).
pub(super) fn declare(b: &mut BoundDecl, n: &Narrowing) {
    match n {
        Narrowing::Kind(op, k) => match b.kinds.iter_mut().find(|(o, _)| o == op) {
            Some(d) => d.1 = *k,
            None => b.kinds.push((op.clone(), *k)),
        },
        Narrowing::Attr(a) => {
            b.opt_in.retain(|o| o.instead_of() != *a);
            if !b.attrs.contains(a) {
                b.attrs.push(*a);
            }
        }
        Narrowing::Row(r) => b.row = Some(r.iter().map(Atom::spelled).collect()),
        Narrowing::Inside(x) => {
            if !b.inside.contains(x) {
                b.inside.push(x.clone());
            }
        }
    }
}
