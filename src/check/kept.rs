//! What a callback handed to a `once` or `linear` op may take an edge to (R-Envelope clause 13).
//! The op's clause runs it at the delimiter of the capability's `with`, with the perform site and
//! every `with` between them in the continuation it holds: a handler installed there is not
//! active, so an edge to it finds none.

use super::*;

/// Whose edges code handed to an op takes, where only a caller or a `with` knows where the
/// handler is installed (`Eff::kept`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Taker {
    /// A capability's, through this op of it: by uid in an `Eff`, by index in a summary.
    Cap(usize, String),
    /// The closure's a caller supplies for the callback parameter of this name.
    Callback(String),
}

/// Whose edges, the capability whose clause runs the code taking them, and the op.
pub(super) type Kept = (Taker, usize, String);

/// An edge code may take, to the handler of a capability (by uid) through one of its ops
/// (`Eff::takes`). `susp`: the op's kind has an S edge, which outlives a clearing of A edges.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Take {
    pub(super) cap: usize,
    pub(super) op: String,
    pub(super) susp: bool,
}

/// Where a capability of a code unit that is not one of its parameters comes from (`Ctx::seats`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Seat {
    /// A `with` here, at this level.
    With(Level),
    /// The own parameter of a closure literal whose body is at this level: each call supplies
    /// it, from outside every `with` of the body.
    Literal(Level),
}

impl Ctx {
    /// Whether the `with` of capability `x` (its node `node`) is inside `u`'s: `None` where only
    /// the code supplying one of them knows.
    fn seated_inside(&self, x: usize, node: Option<usize>, u: &CapInfo) -> Option<bool> {
        match (self.seats.get(&x), self.seats.get(&u.uid)) {
            (Some(Seat::With(a)), Some(Seat::With(b))) => Some(a > b),
            (Some(Seat::With(a)), Some(Seat::Literal(l))) => (a >= l).then_some(true),
            (Some(Seat::Literal(l)), Some(Seat::With(b))) => (b >= l).then_some(false),
            (Some(Seat::Literal(_)), _) | (_, Some(Seat::Literal(_))) => None,
            (Some(Seat::With(_)), None) => Some(true),
            (None, Some(Seat::With(_))) => Some(false),
            (None, None) => node.is_some_and(|n| u.inside.contains(&n)).then_some(false),
        }
    }
}

/// Where code is handed to an op: the message's subject and its place.
pub(super) struct KeptAt<'a> {
    pub(super) who: &'a str,
    pub(super) span: Span,
}

impl Checker<'_> {
    /// The kind op `op` of capability `c` is supplied at.
    fn supplied_kind(&self, c: &CapInfo, op: &str) -> Kind {
        c.sig.kinds.get(op).copied().unwrap_or_else(|| {
            (self.op_subst(&c.sig.effect, &c.sig.args, op)).map_or(Kind::Tail, |d| d.kind)
        })
    }

    /// Code with effect `e` handed to op `op` of `u`, whose clause may run it: what it takes an
    /// edge to must be installed outside `u`'s `with` if the op suspends. Where that is a
    /// caller's to know, `out` records it.
    pub(super) fn keep_code(
        &mut self,
        ctx: &Ctx,
        (e, calls): (Option<&Eff>, &[String]),
        (u, op): (&CapInfo, &str),
        at: &KeptAt<'_>,
        out: &mut Eff,
    ) {
        if !self.supplied_kind(u, op).suspends() {
            return;
        }
        for x in e.into_iter().flat_map(|e| &e.takes) {
            self.keep_cap(ctx, (x.cap, &x.op), (u, op), at, out);
        }
        // What a callback of this code's caller captures was bound outside every `with` here.
        if !matches!(ctx.seats.get(&u.uid), Some(Seat::With(_))) {
            (out.kept).extend(
                calls
                    .iter()
                    .map(|g| (Taker::Callback(g.clone()), u.uid, op.to_string())),
            );
        }
    }

    /// `keep_code` for one capability `x` it takes an edge to, through op `by`.
    fn keep_cap(
        &mut self,
        ctx: &Ctx,
        (x, by): (usize, &str),
        (u, op): (&CapInfo, &str),
        at: &KeptAt<'_>,
        out: &mut Eff,
    ) {
        // An entry of the capability itself is R-NoReentry's.
        if x == u.uid {
            return;
        }
        let found = ctx.scoped_caps().find(|(_, c)| c.uid == x);
        match ctx.seated_inside(x, found.and_then(|(_, c)| c.node), u) {
            Some(false) => {}
            None => {
                let who = Taker::Cap(x, by.to_string());
                out.kept.insert((who, u.uid, op.to_string()));
            }
            Some(true) => {
                let x = found.map_or("a capability", |(n, _)| n);
                let kind = self.supplied_kind(u, op);
                // Unnamed, the op's capability reads the same where a closure's body is checked
                // and where a call by name runs it on another: one fault, one report.
                let msg = format!(
                    "{} may suspend on or abort to `{x}`, whose `with` is inside the one that serves `{op}`: `{op}` is `{kind}`, so its clause runs the callback at that `with`, holding the continuation `{x}`'s `with` is in; install `{x}` outside it, or in the callback",
                    at.who
                );
                self.err(Rule::Envelope, at.span, msg);
            }
        }
    }

    /// The records `kept` of a callee, a handler or drop glue, where `got` is supplied for their
    /// capabilities (by index), judged and, where this code's own caller must, recorded in `out`.
    /// `callback` gives the closure supplied for a callback parameter, as `keep_code` takes one.
    pub(super) fn meet_kept<'e>(
        &mut self,
        ctx: &Ctx,
        kept: impl IntoIterator<Item = &'e Kept>,
        got: impl Fn(usize) -> Option<CapInfo>,
        callback: impl Fn(&str) -> (Option<Eff>, Vec<String>),
        (callee, span): (&str, Span),
        out: &mut Eff,
    ) {
        for (who, u, op) in kept {
            let Some(u) = got(*u).filter(|u| self.supplied_kind(u, op).suspends()) else {
                continue;
            };
            let to = (&u, op.as_str());
            let what = match who {
                Taker::Callback(g) => {
                    format!("the callback passed for `{g}`, handed on by {callee},")
                }
                Taker::Cap(..) => format!("a callback handed on by {callee}"),
            };
            let at = KeptAt { who: &what, span };
            match who {
                Taker::Cap(x, by) => {
                    let Some(x) = got(*x) else { continue };
                    if op_edges(self.supplied_kind(&x, by), false) != Edges::default() {
                        self.keep_cap(ctx, (x.uid, by), to, &at, out);
                    }
                }
                Taker::Callback(g) => {
                    let (e, calls) = callback(g);
                    self.keep_code(ctx, (e.as_ref(), &calls), to, &at, out);
                }
            }
        }
    }
}

impl ClosureSig {
    /// Whether its body hands an op code whose edges only a call supplying its capability
    /// parameters can place: it is called by name.
    pub(super) fn keeps_params(&self) -> bool {
        let own = |u: &usize| self.cap_param_uids.contains(u);
        (self.eff.kept.iter())
            .any(|(who, u, _)| own(u) || matches!(who, Taker::Cap(x, _) if own(x)))
    }
}

impl ClosureSig {
    /// Whether its body hands an op of one of its capability parameters code that may enter
    /// another, which its holder may supply the same instance for (R-NoReentry clause 9): it is
    /// called by name.
    pub(super) fn reenters_params(&self) -> bool {
        let own = |u: &usize| self.cap_param_uids.contains(u);
        (self.eff.reenter_caps.iter()).any(|(x, u)| own(x) && own(u))
    }
}

/// The records of `kept` over capability parameters alone, by index (`index` of a uid).
pub(super) fn export_kept(
    kept: &VecSet<Kept>,
    index: impl Fn(&usize) -> Option<usize>,
) -> BTreeSet<Kept> {
    (kept.iter())
        .filter_map(|(who, u, op)| {
            let who = match who {
                Taker::Cap(x, by) => Taker::Cap(index(x)?, by.clone()),
                other => other.clone(),
            };
            Some((who, index(u)?, op.clone()))
        })
        .collect()
}
