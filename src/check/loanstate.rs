//! Place loans as flow state (R-Loan, *Exclusivity*): what takes a loan (`LoanAt`), the loan and
//! the place it lends (`Loan`, `LoanPlace`), how field paths meet and cover each other, and what
//! ended a loan (`LoanEnd`). The judgements that take and end loans are `loans`'.

use super::*;

/// The loan a borrow expression, payload binder or call result takes (`LoanAt`): the place it
/// lends, as the storage nodes it lies in and its field path there.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Loan {
    pub(super) excl: bool,
    /// The storage nodes the place lies in, every execution of the borrow joined.
    pub(super) base: BTreeSet<usize>,
    /// What lies behind the `&mut`s held at the place (`behind_mut`): of an exclusive loan,
    /// part of `base`, whose loans meet this one, but a write through the borrow lands there
    /// only through those `&mut`s, never directly (`frontier`); of a shared one, storage
    /// outside its place, which a holder whose type may borrow it keeps the loan for
    /// (`may_hold`), and a write there ends through the `&mut`s its place holds (`freezes`).
    pub(super) behind: BTreeSet<usize>,
    /// The path below `base`; a prefix covers its extensions.
    pub(super) path: Vec<Step>,
    /// The loans the place was reached through, which this one refines; never itself.
    pub(super) via: BTreeSet<usize>,
    /// The borrow as written, for diagnostics.
    pub(super) what: String,
    pub(super) span: Span,
    /// Held by the instance for its life: a place under a field of `self` that `bytes_storage`
    /// at this span lends the handler's own region (R-UnsafeScope clause 10).
    pub(super) lent: Option<Span>,
    /// A holder loan (K5, `holder_loan`): of the place holding the `Rc`/`Arc` a shared borrow
    /// points past, which says nothing of where the borrow points (`own_loans`, `target_of`)
    /// and freezes nothing past the handle (`frozen_storage`, `freezes`).
    pub(super) holder: bool,
    /// Taken by a method call of its receiver, which the text borrows without an `&`
    /// (`t.get(&k)`): its report names it by that call, at the call (`Receiver`).
    pub(super) recv: Option<Receiver>,
}

/// A method call `x.m(…)` and its receiver `x`, as written (`Checker::receivers`): the call
/// borrows the receiver though the text has no `&`, so R-Loan's reports name that borrow by the
/// call, never by the borrow elaboration wrote (`&x`, `&mut x`, `array_ref(&v, i)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Receiver {
    pub(super) call: Span,
    pub(super) recv: Span,
}

impl Receiver {
    /// The call as written (`syntax::written`), else `borrow`, the receiver's borrow as
    /// elaboration wrote it.
    pub(super) fn call_text(&self, borrow: &str) -> String {
        crate::syntax::written(self.call, borrow)
    }

    /// The receiver as written, else `borrow`.
    pub(super) fn recv_text(&self, borrow: &str) -> String {
        crate::syntax::written(self.recv, borrow)
    }
}

/// A place as loans see it: the storage it lies in, its field path there, and the loans it is
/// reached through.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct LoanPlace {
    pub(super) base: BTreeSet<usize>,
    /// The part of `base` behind the `&mut`s held at the place (`Loan::behind`).
    pub(super) behind: BTreeSet<usize>,
    pub(super) path: Vec<Step>,
    pub(super) through: BTreeSet<usize>,
}

impl LoanPlace {
    /// Whether no storage holds this place: it is reached through a borrow that has no origins,
    /// a static's (W-Const clause 7).
    pub(super) fn of_static(&self) -> bool {
        self.base.is_empty() && self.behind.is_empty() && self.through.is_empty()
    }
    /// A loan of this place, refining the loans it is reached through.
    pub(super) fn loan(self, excl: bool, what: String, span: Span, lent: Option<Span>) -> Loan {
        Loan {
            excl,
            base: self.base,
            behind: self.behind,
            path: self.path,
            via: self.through,
            what,
            span,
            lent,
            holder: false,
            recv: None,
        }
    }
}

/// `p` up to its first unknown step.
pub(super) fn known(p: &[Step]) -> &[Step] {
    &p[..p.iter().position(|x| *x == Step::Any).unwrap_or(p.len())]
}

/// Whether one path covers part of the other; past an unknown step, every path does. A box
/// holds one value, so its dereference steps are no part of the comparison: a callee's
/// footprint (`{b.x}`) names fields only, and meets the loan of `w.b.x` (`b.*.x`).
pub(super) fn paths_meet(a: &[Step], b: &[Step]) -> bool {
    steps_meet(a, b, &[Step::Deref])
}

/// `paths_meet` of two places in one element range, whose element storage (`Step::Elems`, a
/// callee's footprint) is the range itself.
pub(super) fn range_paths_meet(a: &[Step], b: &[Step]) -> bool {
    steps_meet(a, b, &[Step::Deref, Step::Elems])
}

/// Whether `a` and `b`, without their `skip` steps, cover part of each other.
pub(super) fn steps_meet(a: &[Step], b: &[Step], skip: &[Step]) -> bool {
    let steps = |p| known(p).iter().filter(|x| !skip.contains(x));
    steps(a).zip(steps(b)).all(|(x, y)| x == y)
}

/// Whether `b` covers `a`: it is `a`, or a known prefix of `a` and an unknown step.
pub(super) fn path_covers(b: &[Step], a: &[Step]) -> bool {
    a == b
        || matches!(b.split_last(), Some((Step::Any, pre))
            if known(pre).len() == pre.len() && known(a).starts_with(pre))
}

/// Joins `a` into `b`, which then covers both: their common known prefix and an unknown step
/// unless it covered `a` already. Whether `b` grew.
pub(super) fn join_into(b: &mut Vec<Step>, a: &[Step]) -> bool {
    if path_covers(b, a) {
        return false;
    }
    let n = (known(a).iter().zip(known(b)))
        .take_while(|(x, y)| x == y)
        .count();
    b.truncate(n);
    b.push(Step::Any);
    true
}

/// What ended a loan, as its R-Loan report words it (`report_ended_loan`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LoanEnd {
    /// A write of an overlapping place, an `&mut` of one, or code run or handed on that writes
    /// it (R-Loan clause 15): the writer, as "`&mut n`" or "the call of `set`, which …".
    Write(String),
    /// A method call's `&mut` borrow of its receiver, made as the receiver is reached (an
    /// indexed one's `&mut v`, `v[i].push(x)`), which ends the loans of an overlapping place as
    /// any `&mut` does: the call and the receiver, as `Receiver` names them, and the call's
    /// span.
    Receiver {
        call: String,
        recv: String,
        at: Span,
    },
    /// A shared borrow of an overlapping place, which ends an exclusive loan (R-Loan clause 14,
    /// both ways): the borrow and its place, as written, and where a method call takes it of
    /// its receiver, that call's span (`Receiver`), the borrow then the call.
    Shared {
        borrow: String,
        place: String,
        call: Option<Span>,
    },
    /// A use of the value holding the `&mut` a reborrow was taken through (R-Loan clause 14):
    /// the value as written.
    Use(String),
    /// A borrow of a place holding `&mut`s, which lends what they point to (R-Loan clause 14):
    /// the borrow and the place as written, whether it is shared, whether it is a closure's
    /// capture (`Checker::closure_captures`), and the loans of those `&mut`s, through which an
    /// ended loan may have been taken.
    Behind {
        borrow: String,
        holder: String,
        shared: bool,
        closure: bool,
        via: std::collections::BTreeSet<usize>,
    },
}

impl LoanEnd {
    /// The end as the subject of "which … ended".
    pub(super) fn cause(&self) -> String {
        match self {
            LoanEnd::Write(c) => c.clone(),
            LoanEnd::Receiver { call, recv, .. } => {
                format!("the `&mut` borrow of `{recv}` that `{call}` takes")
            }
            LoanEnd::Shared {
                borrow,
                place,
                call: Some(_),
            } => format!("the shared borrow of `{place}` that `{borrow}` takes"),
            LoanEnd::Shared { borrow, .. } => format!("the shared borrow `{borrow}`"),
            LoanEnd::Use(v) => format!("the use of `{v}`"),
            LoanEnd::Behind {
                borrow,
                shared: true,
                ..
            } => format!("the shared borrow `{borrow}`"),
            LoanEnd::Behind { borrow, .. } => format!("`{borrow}`"),
        }
    }
}

/// What takes a loan: a borrow expression (a by-borrow `match`'s scrutinee among them), payload
/// binder `binder` of arm `arm` of the by-borrow `match` whose scrutinee is `expr`, the result
/// of a call or perform (`result_loan`; a shared one borrowing an instance's state, of what the
/// `&mut`s held there point to too), or a shared borrow expression of handler state, which no
/// loan of its place freezes, of what the `&mut`s held there point to (`behind_loan`), or a
/// shared borrow expression of storage in an `Rc` or `Arc` payload, of the place holding the
/// handle (`holder_loan`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum LoanAt {
    Borrow(ExprId),
    Binder {
        expr: ExprId,
        arm: usize,
        binder: usize,
    },
    Result(ExprId),
    Behind(ExprId),
    Holder(ExprId),
}

impl Loan {
    /// The note a report gets of a later use, at `span`, of `loan`, its other borrow.
    pub(super) fn used_later(&self, span: Span) -> Note {
        let kind = if self.excl { "mutable" } else { "shared" };
        Note {
            span,
            msg: format!("the {kind} borrow {} is used later here", self.named()),
            surface: None,
        }
    }

    /// The loan as a report names it after its kind ("the shared …"): its borrow as written,
    /// "`&x`", or a method call's of its receiver, "of `t` that `t.get(&k)` takes".
    pub(super) fn named(&self) -> String {
        match &self.recv {
            Some(r) => format!(
                "of `{}` that `{}` takes",
                r.recv_text(&self.what),
                r.call_text(&self.what)
            ),
            None => format!("`{}`", self.what),
        }
    }

    /// Where the loan is taken, as its report points: the method call taking it of its
    /// receiver, else its own span.
    pub(super) fn taken_at(&self) -> Span {
        self.recv.map_or(self.span, |r| r.call)
    }
}
