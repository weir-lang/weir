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
    /// The places of the `&mut`s its borrow went through (`w` of `&*w`), by which it meets an
    /// exclusive loan of one of them in one value (`held_beside`).
    pub(super) past: Vec<Spot>,
    /// Where it lends instead if a pointer it was taken through holds an `&mut` it may
    /// (`repoint`): `p.v` of `&mut p.v`, wherever `p` points.
    pub(super) may: BTreeMap<Way, Spot>,
    /// The borrows its place lies below that lend one no path names (`under`).
    pub(super) below: Vec<Below>,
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
    /// An `&mut` a pointer may hold, and may not (`Repoint`): no value's own (`own_loans`), and
    /// borrows and writes end none. A write through the pointer may land on its place
    /// (`ended_by`), which only shared loans lending does not freeze (`frozen_storage`).
    pub(super) repoint: Option<Repoint>,
    /// Taken by a method call of its receiver, which the text borrows without an `&`
    /// (`t.get(&k)`): its report names it by that call, at the call (`Receiver`).
    pub(super) recv: Option<Receiver>,
    /// What holds it may start anywhere in the place lent, which nothing says: a call's result, or
    /// a range whose bounds a loop's pass forgot (`ElementRange::starts`).
    pub(super) unplaced: bool,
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

/// How a place is reached by name from the value a local holds (`Checker::route`): the local,
/// and the fields, boxes and borrows on the way, those two a `Step::Deref`. While nothing writes
/// where the borrows lie, two places are apart where their routes part: each `&mut` in one value
/// is alone in leading where it does (R-Loan clause 30; `Flow::routes`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Route {
    pub(super) of: usize,
    pub(super) at: Vec<Step>,
    /// The storage the borrows on the way lie in.
    pub(super) by: BTreeSet<usize>,
    /// The way to what all this lies in, where the value in `of` was made from that: a half split
    /// again lies in the half.
    pub(super) above: Option<Box<Route>>,
}

impl Route {
    /// To the value local `of` holds.
    pub(super) fn to(of: usize) -> Route {
        Route {
            of,
            at: Vec::new(),
            by: BTreeSet::new(),
            above: None,
        }
    }

    /// The same way where each node has the number `named` gives it.
    pub(super) fn renamed(&self, named: &dyn Fn(usize) -> usize) -> Route {
        Route {
            of: named(self.of),
            at: self.at.clone(),
            by: self.by.iter().map(|&x| named(x)).collect(),
            above: (self.above.as_ref()).map(|r| Box::new(r.renamed(named))),
        }
    }

    /// Leaves what holds once `written` is written; whether the way itself does.
    pub(super) fn keep_past(&mut self, written: &BTreeSet<usize>) -> bool {
        if self.above.as_mut().is_some_and(|r| !r.keep_past(written)) {
            self.above = None;
        }
        !self.is_lost(written)
    }

    /// Leaves what `o`, the way on another path, says too; whether that is anything.
    pub(super) fn join(&mut self, o: &Route) -> bool {
        if (self.of, &self.at, &self.by) != (o.of, &o.at, &o.by) {
            return false;
        }
        let both = self.above.as_mut().zip(o.above.as_ref());
        if !both.is_some_and(|(r, o)| r.join(o)) {
            self.above = None;
        }
        true
    }

    /// What stands in a closure's body for local `x` of the code it is written in, which it did not
    /// capture: no number of a local of its own.
    pub(super) fn outside(x: usize) -> usize {
        x | 1 << (usize::BITS - 1)
    }

    /// Whether it says more than the last borrow on the way does: that lies at a field.
    pub(super) fn tells(&self) -> bool {
        !self.by.is_empty() && (self.at.iter().rposition(|s| *s == Step::Deref)) > Some(0)
    }

    /// Whether a write of `written` may lead it elsewhere.
    pub(super) fn is_lost(&self, written: &BTreeSet<usize>) -> bool {
        written.contains(&self.of) || !written.is_disjoint(&self.by)
    }

    /// Whether two places these lead to share nothing.
    pub(super) fn parts(&self, o: &Route) -> bool {
        fn up(r: &Route) -> impl Iterator<Item = &Route> {
            std::iter::successors(Some(r), |r| r.above.as_deref())
        }
        up(self).any(|a| up(o).any(|b| a.of == b.of && !paths_meet(&a.at, &b.at)))
    }
}

/// A place below what one borrow lends, wherever that is (`w.a` of `w = pick(&mut all)`): the
/// loan the borrow holds, and how much of the place's path is that borrow's. Two places below
/// one lie where their steps past it say (`Ctx::apart_below`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Below {
    pub(super) of: usize,
    pub(super) depth: usize,
}

/// A place as loans see it: the storage it lies in, its field path there, and the loans it is
/// reached through.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct LoanPlace {
    pub(super) base: BTreeSet<usize>,
    /// The part of `base` behind the `&mut`s held at the place (`Loan::behind`).
    pub(super) behind: BTreeSet<usize>,
    pub(super) path: Vec<Step>,
    /// How much of `path` the borrow it was reached through lends, where `target_of` says: the
    /// steps past it are below that borrow's place, wherever that is.
    pub(super) depth: Option<usize>,
    pub(super) through: BTreeSet<usize>,
    /// Where the borrow it was reached through may lend instead (`Loan::may`), each without the
    /// steps past `depth` (`spots`).
    pub(super) may: BTreeMap<Way, Spot>,
    /// As `Loan::below`.
    pub(super) below: Vec<Below>,
    /// How it is written, where that is asked.
    pub(super) route: Option<Route>,
    /// Where the borrow it was reached through may lend one of several places, the loans it
    /// holds that lend them: a use may go by any one of these alone.
    pub(super) lent_by: Vec<usize>,
}

/// How a borrow may come to lend another place than its own (`Loan::may`): the node of the
/// loan a pointer on the way may hold, and the borrow's loan that says so, or that node again
/// for the pointer itself. Two re-points in a row leave a pointer on the first node or a step
/// below it, by two ways; a loop's passes find the same ones again.
pub(super) type Way = (usize, usize);

/// Storage and a path below it: where a loan may lend (`Loan::may`).
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Spot {
    pub(super) base: BTreeSet<usize>,
    pub(super) path: Vec<Step>,
}

/// Joins `spot` into what `may` says of `way`, which then covers both. Whether it grew.
pub(super) fn join_spot(may: &mut BTreeMap<Way, Spot>, way: Way, spot: Spot) -> bool {
    match may.get_mut(&way) {
        Some(s) => {
            let more = !spot.base.is_subset(&s.base);
            s.base.extend(spot.base);
            join_into(&mut s.path, &spot.path) || more
        }
        None => {
            may.insert(way, spot);
            true
        }
    }
}

/// Whether places `a` and `b` lie apart in the storage they share, `at` alone if given: some
/// they do share, and at paths of it that do not meet.
pub(super) fn spots_apart(a: &[Spot], b: &[Spot], at: Option<usize>) -> bool {
    let share = |x: &Spot, y: &Spot| match at {
        Some(s) => x.base.contains(&s) && y.base.contains(&s),
        None => !x.base.is_disjoint(&y.base),
    };
    let mut shared = (a.iter())
        .flat_map(|x| b.iter().map(move |y| (x, y)))
        .filter(|(x, y)| share(x, y))
        .peekable();
    shared.peek().is_some() && shared.all(|(x, y)| !paths_meet(&x.path, &y.path))
}

impl LoanPlace {
    /// A place at steps no path says, of storage to be named: what is written below it is there
    /// too.
    pub(super) fn somewhere() -> LoanPlace {
        LoanPlace {
            path: vec![Step::Any],
            ..LoanPlace::default()
        }
    }
    /// Whether no storage holds this place: it is reached through a borrow that has no origins,
    /// a static's (W-Const clause 7).
    pub(super) fn of_static(&self) -> bool {
        self.base.is_empty() && self.behind.is_empty() && self.through.is_empty()
    }
    /// The places this one is instead (`may`), each with its steps below the borrow's own.
    pub(super) fn spots(&self) -> impl Iterator<Item = (Way, Spot)> {
        self.may.iter().map(|(&g, s)| {
            let mut s = s.clone();
            s.path
                .extend_from_slice(self.depth.map_or(&[], |n| &self.path[n..]));
            (g, s)
        })
    }
    /// A loan of this place, refining the loans it is reached through.
    pub(super) fn loan(self, excl: bool, what: String, span: Span, lent: Option<Span>) -> Loan {
        Loan {
            may: self.spots().collect(),
            below: self.below,
            excl,
            base: self.base,
            behind: self.behind,
            path: self.path,
            via: self.through,
            past: Vec::new(),
            what,
            span,
            lent,
            holder: false,
            repoint: None,
            recv: None,
            unplaced: false,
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
    /// both ways): the borrow and its place, as written, where a method call takes it of its
    /// receiver, that call's span (`Receiver`), the borrow then the call, and whether it is a
    /// closure's capture (`Checker::closure_captures`).
    Shared {
        borrow: String,
        place: String,
        call: Option<Span>,
        closure: bool,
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

/// Why a pointer may hold an `&mut` its own loans do not say it does (`Loan::repoint`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Repoint {
    /// A closure's capture may have been given it before the body runs (W-ClosureBorrow
    /// clause 6): the loan's own place.
    Given,
    /// A path re-pointed the pointer with an `&mut` taken through this loan, and one it joins
    /// did not (`Ctx::held_past`): that loan's place, as it is now.
    Past(usize),
}

/// The `&mut` a pointer may hold (`Loan::repoint`) that a loan ended for: the capture that may
/// have been given it, if one, the borrow and where the code takes it.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Given {
    pub(super) capture: Option<String>,
    pub(super) borrow: String,
    pub(super) at: Span,
}

/// What ended a loan, where, and the re-point it met the loan at, if only there.
pub(super) type LoanEnded = (LoanEnd, Span, Option<Given>);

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
                ..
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
/// handle (`holder_loan`), or a closure's capture `capture`, re-pointed before the body runs, of
/// its `nth` place there, or loan `Past(l)` where a pointer may still hold it (`Loan::repoint`),
/// or loan `l` as a loop's earlier pass took it (`Last(l)`, `Ctx::last_pass`).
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
    Repoint {
        capture: usize,
        nth: usize,
    },
    Past(usize),
    Last(usize),
    Kept(ExprId),
}

impl Loan {
    /// The loan without what it says of the nodes from `n0` on, which a loop pass made: what the
    /// pass's undo leaves, and what the loop compares to be stable. Places that come to be the
    /// same are one, or each pass would add to them.
    pub(super) fn cut(mut self, n0: usize) -> Loan {
        let Loan {
            base,
            behind,
            via,
            past,
            may,
            below,
            excl: _,
            path: _,
            what: _,
            span: _,
            lent: _,
            holder: _,
            repoint: _,
            recv: _,
            unplaced: _,
        } = &mut self;
        for nodes in [base, behind, via] {
            nodes.retain(|&x| x < n0);
        }
        may.retain(|&(g, by), _| g < n0 && by < n0);
        for s in may.values_mut().chain(past.iter_mut()) {
            s.base.retain(|&x| x < n0);
        }
        let mut kept: Vec<Spot> = Vec::with_capacity(past.len());
        for s in std::mem::take(past) {
            if !s.base.is_empty() && !kept.contains(&s) {
                kept.push(s);
            }
        }
        *past = kept;
        below.retain(|b| b.of < n0);
        self
    }

    /// The borrows a place below that of this loan, `l`, lies below: `l`'s holder among them
    /// where the loan lends a place no path names, and no pointer on the way may hold another.
    pub(super) fn under(&self, l: usize) -> Vec<Below> {
        let mut out = self.below.clone();
        if self.path.last() == Some(&Step::Any) && self.may.is_empty() {
            let depth = self.path.len();
            out.push(Below { of: l, depth });
        }
        out
    }

    /// Taken again below `below`, as a loop's next pass takes it: below what both say.
    pub(super) fn also_below(&mut self, below: &[Below]) {
        self.below.retain(|b| below.contains(b));
    }

    /// What a report notes of a later use of the loan, its other borrow.
    pub(super) fn used_later(&self) -> String {
        let kind = if self.excl { "mutable" } else { "shared" };
        format!("the {kind} borrow {} is used later here", self.named())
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
