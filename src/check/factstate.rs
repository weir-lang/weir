//! Decision 15's fact fragment (R-Fact), as flow state: difference constraints `x − y ≤ c`
//! over integer terms, closed by shortest paths, and disequalities `x ≠ c`, a bound one sits on
//! held one tighter. `Facts` is pure data, the state each path carries, kept per term in split
//! normal form and capped (decision 565), so its cost follows the bounds that are not through
//! `0`; with it the terms a unit numbers (`FieldTerms`), element ranges and what an `ensures`
//! function returns. The judgements that read programs into it are `facts`'.

use super::*;
use std::borrow::Cow;

/// What a field of a struct literal held once that was made, and whether by its type an `&mut`.
pub(super) struct Part {
    pub(super) field: String,
    pub(super) held: std::collections::BTreeSet<usize>,
    pub(super) muts: bool,
}

/// A term of the fragment: an integer local of the code unit, an integer field read through a
/// path from a local (`FieldTerms` numbers them), or the constant zero, against which a
/// constant bound `x ≤ c` is written `x − 0 ≤ c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Term {
    Zero,
    Local(usize),
    Field(usize),
    /// A value fixed where it was taken (an element range's bound at the call that lent it),
    /// which no write changes (`Ctx::ghosts`).
    Ghost(usize),
}

impl Term {
    /// The order key: kind, then number, in one integer, so the tables facts search compare
    /// one word.
    fn key(self) -> u64 {
        let (kind, n) = match self {
            Term::Zero => (0, 0),
            Term::Local(n) => (1, n),
            Term::Field(n) => (2, n),
            Term::Ghost(n) => (3, n),
        };
        (kind << 62) | n as u64
    }
}

impl Ord for Term {
    fn cmp(&self, o: &Term) -> std::cmp::Ordering {
        self.key().cmp(&o.key())
    }
}

impl PartialOrd for Term {
    fn partial_cmp(&self, o: &Term) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

/// A value of the fragment: `term + offset`, or a constant when `term` is `None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Affine {
    pub(super) term: Option<Term>,
    pub(super) offset: i128,
}

impl Affine {
    pub(super) fn constant(c: i128) -> Affine {
        Affine {
            term: None,
            offset: c,
        }
    }

    pub(super) fn local(id: usize) -> Affine {
        Affine::term(Term::Local(id))
    }

    pub(super) fn term(t: Term) -> Affine {
        Affine {
            term: Some(t),
            offset: 0,
        }
    }

    pub(super) fn plus(self, c: i128) -> Affine {
        Affine {
            offset: self.offset + c,
            ..self
        }
    }

    /// `a + b`, when it is a value of the fragment: one side is a constant.
    pub(super) fn add(a: Affine, b: Affine) -> Option<Affine> {
        match (a.term, b.term) {
            (_, None) => Some(a.plus(b.offset)),
            (None, _) => Some(b.plus(a.offset)),
            _ => None,
        }
    }

    /// `a − b`, when it is a value of the fragment: `b` is a constant.
    pub(super) fn sub(a: Affine, b: Affine) -> Option<Affine> {
        b.term.is_none().then(|| a.plus(-b.offset))
    }

    /// The term, with a constant written as `0 + c`.
    fn parts(self) -> (Term, i128) {
        (self.term.unwrap_or(Term::Zero), self.offset)
    }
}

/// A comparison `a op b` that holds on a path (a branch condition).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Atom {
    Le(Affine, Affine),
    Lt(Affine, Affine),
    Eq(Affine, Affine),
    Ne(Affine, Affine),
}

impl Atom {
    /// Its two sides.
    pub(super) fn affines(&self) -> [Affine; 2] {
        match *self {
            Atom::Le(a, b) | Atom::Lt(a, b) | Atom::Eq(a, b) | Atom::Ne(a, b) => [a, b],
        }
    }
}

/// No bound is known.
const UNBOUNDED: i128 = i128::MAX;

/// How many bounds `t − u ≤ c` a term keeps with other terms `u` beyond what the bounds against
/// `0` imply, and how many `u − t ≤ c` (core.md R-OverflowFact clause 5): a term past either keeps
/// only its bounds against `0`. Closure relates every pair of terms a chain of bounds connects,
/// so without a cap one path's facts grow with the square of its terms.
pub(super) const RELATED_CAP: usize = 64;

/// How many disequalities `t ≠ k` a term keeps (core.md R-OverflowFact clause 5): one more drops
/// the `k` farthest from `0`. An `else if` chain testing one term would otherwise keep one per
/// arm on each of its paths.
const NE_CAP: usize = 16;

/// `a + b` for bounds: unbounded when either is.
fn sum(a: i128, b: i128) -> i128 {
    if a == UNBOUNDED || b == UNBOUNDED {
        UNBOUNDED
    } else {
        a + b
    }
}

/// A map keyed by term, as a vector sorted by term: a path's facts name few terms and a term
/// mostly sorts after those before it (locals number as they are declared), so lookups search
/// one allocation and inserts append.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ByTerm<V>(Vec<(Term, V)>);

impl<V> Default for ByTerm<V> {
    fn default() -> Self {
        ByTerm(Vec::new())
    }
}

impl<V> FromIterator<(Term, V)> for ByTerm<V> {
    /// From entries in term order.
    fn from_iter<I: IntoIterator<Item = (Term, V)>>(entries: I) -> Self {
        let v: Vec<(Term, V)> = entries.into_iter().collect();
        debug_assert!(v.is_sorted_by(|a, b| a.0 < b.0), "terms out of order");
        ByTerm(v)
    }
}

impl<V> ByTerm<V> {
    fn at(&self, u: &Term) -> Result<usize, usize> {
        self.0.binary_search_by(|e| e.0.cmp(u))
    }

    fn get(&self, u: &Term) -> Option<&V> {
        self.at(u).ok().map(|i| &self.0[i].1)
    }

    fn get_mut(&mut self, u: &Term) -> Option<&mut V> {
        let i = self.at(u).ok()?;
        Some(&mut self.0[i].1)
    }

    fn contains_key(&self, u: &Term) -> bool {
        self.at(u).is_ok()
    }

    /// `u`'s entry, `new()` if there is none.
    fn entry(&mut self, u: Term, new: impl FnOnce() -> V) -> &mut V {
        let i = self.at(&u).unwrap_or_else(|i| {
            self.0.insert(i, (u, new()));
            i
        });
        &mut self.0[i].1
    }

    fn remove(&mut self, u: &Term) -> Option<V> {
        self.at(u).ok().map(|i| self.0.remove(i).1)
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn iter(&self) -> impl Iterator<Item = (&Term, &V)> + Clone {
        self.0.iter().map(|(u, e)| (u, e))
    }

    fn keys(&self) -> impl Iterator<Item = &Term> {
        self.0.iter().map(|e| &e.0)
    }

    fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|e| &e.1)
    }

    fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().map(|e| &mut e.1)
    }

    /// The entries from term `from` up to, not including, `to`.
    fn range(&self, from: Term, to: Term) -> impl Iterator<Item = (&Term, &V)> {
        let (lo, hi) = (
            self.0.partition_point(|e| e.0 < from),
            self.0.partition_point(|e| e.0 < to),
        );
        self.0[lo..hi].iter().map(|(u, e)| (u, e))
    }
}

/// A term's kept bounds per other term.
type Related = ByTerm<(i128, i128)>;

/// What a path knows of one term `t` other than `Zero`, in split normal form: its bounds against
/// `0`, and the bounds against other terms `u` those do not imply (`t − u ≤ c` is kept only when
/// `c < up(t) + down(u)`, the bound through `0`). Constants and type ranges are bounds against
/// `0`, so most terms keep none of the second kind and a path's facts grow with its terms.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TermFacts {
    /// `t − 0 ≤ up`.
    up: i128,
    /// `0 − t ≤ down`.
    down: i128,
    /// Per other term `u`, the kept bounds `(t − u, u − t)`, `UNBOUNDED` where none is kept
    /// (never both); `u`'s entry for `t` mirrors it.
    rel: Related,
    /// `t ≠ k` for each `k`, ascending; at most `NE_CAP`.
    ne: Vec<i128>,
    /// `t − u ≠ c` for each `(u, c)`, ascending; at most `NE_CAP`; `u`'s entry holds
    /// `u − t ≠ −c`. One the bounds already imply is not added.
    dne: Vec<(Term, i128)>,
}

impl TermFacts {
    const EMPTY: TermFacts = TermFacts {
        up: UNBOUNDED,
        down: UNBOUNDED,
        rel: ByTerm(Vec::new()),
        ne: Vec::new(),
        dne: Vec::new(),
    };

    fn is_empty(&self) -> bool {
        self.up == UNBOUNDED
            && self.down == UNBOUNDED
            && self.rel.is_empty()
            && self.ne.is_empty()
            && self.dne.is_empty()
    }

    /// More than `RELATED_CAP` kept bounds `t − u`, or `u − t`.
    fn over_cap(&self) -> bool {
        if self.rel.len() <= RELATED_CAP {
            return false;
        }
        let (mut outs, mut ins) = (0, 0);
        for &(o, i) in self.rel.values() {
            outs += usize::from(o != UNBOUNDED);
            ins += usize::from(i != UNBOUNDED);
        }
        outs > RELATED_CAP || ins > RELATED_CAP
    }

    /// Whether `t ≠ k` follows: it is recorded, or `k` lies outside the bounds against `0`.
    fn entails_ne(&self, k: i128) -> bool {
        self.ne.binary_search(&k).is_ok() || self.up < k || self.down < -k
    }

    /// Whether a disequality is recorded of `t`.
    fn differs(&self) -> bool {
        !self.ne.is_empty() || !self.dne.is_empty()
    }
}

/// Drops the disequality farthest from `0` (of two as far, the positive one) until `NE_CAP`
/// remain.
fn cap_ne(ne: &mut Vec<i128>) {
    while ne.len() > NE_CAP {
        if ne[0].unsigned_abs() > ne[ne.len() - 1].unsigned_abs() {
            ne.remove(0);
        } else {
            ne.pop();
        }
    }
}

/// One path's facts, per term other than `Zero`.
type Terms = ByTerm<TermFacts>;

fn up(m: &Terms, t: Term) -> i128 {
    m.get(&t).map_or(UNBOUNDED, |n| n.up)
}

fn down(m: &Terms, t: Term) -> i128 {
    m.get(&t).map_or(UNBOUNDED, |n| n.down)
}

/// The tightest `c` with `x − y ≤ c`, for `x ≠ y`: kept, or through `0`.
fn get(m: &Terms, x: Term, y: Term) -> i128 {
    match (x, y) {
        (_, Term::Zero) => up(m, x),
        (Term::Zero, _) => down(m, y),
        _ => {
            let n = m.get(&x);
            let via = sum(n.map_or(UNBOUNDED, |n| n.up), down(m, y));
            (n.and_then(|n| n.rel.get(&y))).map_or(via, |e| e.0.min(via))
        }
    }
}

/// The other terms `t` keeps a bound with: `t − u` for `Some(true)`, `u − t` for `Some(false)`,
/// either for `None`.
fn partners(m: &Terms, t: Term, out: Option<bool>) -> impl Iterator<Item = Term> + '_ {
    (m.get(&t).into_iter())
        .flat_map(|n| n.rel.iter())
        .filter(move |(_, e)| match out {
            Some(true) => e.0 != UNBOUNDED,
            Some(false) => e.1 != UNBOUNDED,
            None => true,
        })
        .map(|(&u, _)| u)
}

fn has(sorted: &[Term], t: Term) -> bool {
    sorted.binary_search(&t).is_ok()
}

fn node_mut(m: &mut Terms, t: Term) -> &mut TermFacts {
    m.entry(t, || TermFacts::EMPTY)
}

/// Removes `t`'s entry if it says nothing.
fn prune(m: &mut Terms, t: Term) {
    if m.get(&t).is_some_and(|n| n.is_empty()) {
        m.remove(&t);
    }
}

/// Keeps `x − y ≤ c` (`UNBOUNDED`: keeps none), in both terms' entries. Whether either now
/// relates to more than `RELATED_CAP` terms, so may be past the cap.
fn set_rel(m: &mut Terms, x: Term, y: Term, c: i128) -> bool {
    if c == UNBOUNDED && !m.get(&x).is_some_and(|n| n.rel.contains_key(&y)) {
        return false;
    }
    let mut crowded = false;
    for (t, u, out) in [(x, y, true), (y, x, false)] {
        let rel = &mut node_mut(m, t).rel;
        let e = rel.entry(u, || (UNBOUNDED, UNBOUNDED));
        *(if out { &mut e.0 } else { &mut e.1 }) = c;
        if *e == (UNBOUNDED, UNBOUNDED) {
            rel.remove(&u);
            prune(m, t);
        } else {
            crowded |= rel.len() > RELATED_CAP;
        }
    }
    crowded
}

/// Drops the kept bounds of `t` (`t − u` for `out`, else `u − t`) that the bounds against `0`
/// now imply.
fn prune_implied(m: &mut Terms, t: Term, out: bool) {
    let Some(n) = m.get(&t).filter(|n| !n.rel.is_empty()) else {
        return;
    };
    let implied: Vec<Term> = (n.rel.iter())
        .filter(|&(&u, &(o, i))| match out {
            true => o != UNBOUNDED && o >= sum(n.up, down(m, u)),
            false => i != UNBOUNDED && i >= sum(up(m, u), n.down),
        })
        .map(|(&u, _)| u)
        .collect();
    for u in implied {
        let (x, y) = if out { (t, u) } else { (u, t) };
        set_rel(m, x, y, UNBOUNDED);
    }
}

/// Forgets the kept bounds of `t` with other terms, keeping its bounds against `0`. The facts
/// stay closed: a chain through `t` now bounds `u − v` by at least `up(u) + down(v)`, since
/// `up(t) + down(t) ≥ 0`.
fn unrelate(m: &mut Terms, t: Term) {
    let others: Vec<Term> = (m.get(&t).into_iter())
        .flat_map(|n| n.rel.keys().copied())
        .collect();
    if others.is_empty() {
        return;
    }
    node_mut(m, t).rel.clear();
    prune(m, t);
    for u in others {
        node_mut(m, u).rel.remove(&t);
        prune(m, u);
    }
}

/// Every fact about `t`.
fn forget(m: &mut Terms, t: Term) {
    unrelate(m, t);
    let dne = m.get(&t).map(|n| n.dne.clone()).unwrap_or_default();
    for (u, c) in dne {
        unset_dne(m, u, (t, -c));
    }
    m.remove(&t);
}

/// Whether `t − u ≠ c` follows from `m` (`t ≠ u`, neither `Zero`): it is recorded, or the
/// bounds keep `t − u` off `c`.
fn dne_holds(m: &Terms, t: Term, u: Term, c: i128) -> bool {
    m.get(&t)
        .is_some_and(|n| n.dne.binary_search(&(u, c)).is_ok())
        || get(m, t, u) < c
        || get(m, u, t) < -c
}

/// Records `t − u ≠ c` in both terms' entries; past `NE_CAP` a term drops its last `(u, c)`
/// in term order, from both entries.
fn set_dne(m: &mut Terms, t: Term, u: Term, c: i128) {
    for (x, y, k) in [(t, u, c), (u, t, -c)] {
        let d = &mut node_mut(m, x).dne;
        if let Err(at) = d.binary_search(&(y, k)) {
            d.insert(at, (y, k));
        }
    }
    for x in [t, u] {
        while m.get(&x).is_some_and(|n| n.dne.len() > NE_CAP) {
            let (y, k) = node_mut(m, x).dne.pop().expect("past the cap");
            unset_dne(m, y, (x, -k));
        }
    }
}

/// Drops `t − u ≠ c` from `t`'s entry alone (its mirror is the caller's).
fn unset_dne(m: &mut Terms, t: Term, e: (Term, i128)) {
    if let Some(n) = m.get_mut(&t)
        && let Ok(at) = n.dne.binary_search(&e)
    {
        n.dne.remove(at);
        prune(m, t);
    }
}

/// Sets `t`'s bound against `0`, `t ≤ c` for `out`, else `0 − t ≤ c`; `touched` gains `t`
/// where it records a disequality, which the new bound may sit on (`Facts::tighten`).
fn set_bound(m: &mut Terms, t: Term, out: bool, c: i128, touched: &mut Vec<Term>) {
    let n = node_mut(m, t);
    *(if out { &mut n.up } else { &mut n.down }) = c;
    if n.differs() {
        touched.push(t);
    }
}

/// The bounds of `t` that a disequality recorded of it sits on, each as the bound one tighter
/// that holds over the integers: `t ≤ k` beside `t ≠ k` is `t ≤ k − 1`, `t − u ≤ c` beside
/// `t − u ≠ c` is `t − u ≤ c − 1`.
fn excluded(m: &Terms, t: Term, out: &mut Vec<(Term, Term, i128)>) {
    let Some(n) = m.get(&t) else {
        return;
    };
    for &k in &n.ne {
        if n.up == k {
            out.push((t, Term::Zero, k - 1));
        }
        if n.down == -k {
            out.push((Term::Zero, t, -k - 1));
        }
    }
    for &(u, c) in &n.dne {
        if get(m, t, u) == c {
            out.push((t, u, c - 1));
        }
        if get(m, u, t) == -c {
            out.push((u, t, -c - 1));
        }
    }
}

/// The terms `t` equals on these facts, each `(w, d)` with `t = w + d`: `t` itself, `0` where
/// its bounds against `0` meet, and each term a kept bound pins it to, in term order.
fn equals(m: &Terms, t: Term) -> impl Iterator<Item = (Term, i128)> + Clone + '_ {
    let n = (t != Term::Zero).then(|| m.get(&t)).flatten();
    let zero = n
        .filter(|n| n.up != UNBOUNDED && n.up == -n.down)
        .map(|n| (Term::Zero, n.up));
    let pinned = (n.into_iter().flat_map(|n| n.rel.iter()))
        .filter(|(_, (o, i))| *o != UNBOUNDED && *o == -*i)
        .map(|(&w, &(o, _))| (w, o));
    std::iter::once((t, 0)).chain(zero).chain(pinned)
}

/// Before `x` is forgotten: each `x − u ≠ c` it keeps becomes `w − u ≠ c − d` for the first
/// other term `w` a kept bound pins it to (`x = w + d`), so a value fixed from `x` (an element
/// range's ghost bound, R-Disjoint) keeps what `x` was known to differ from.
fn hand_on_dne(m: &mut Terms, x: Term) {
    let dne = match m.get(&x) {
        Some(n) if !n.dne.is_empty() => n.dne.clone(),
        _ => return,
    };
    let Some((w, d)) = (equals(m, x).skip(1)).find(|e| e.0 != Term::Zero) else {
        return;
    };
    for (u, c) in dne {
        if u != w && !dne_holds(m, w, u, c - d) {
            set_dne(m, w, u, c - d);
        }
    }
}

/// Each of `ts` past `RELATED_CAP` keeps only its bounds against `0`, all at once.
fn cap_related(m: &mut Terms, ts: impl IntoIterator<Item = Term>) {
    let over: Vec<Term> = (ts.into_iter())
        .filter(|t| m.get(t).is_some_and(|n| n.over_cap()))
        .collect();
    for t in over {
        unrelate(m, t);
    }
}

/// `(u, a)` for each kept `u − x ≤ a`.
fn kept_into(m: &Terms, x: Term) -> impl Iterator<Item = (Term, i128)> + Clone + '_ {
    (m.get(&x).into_iter())
        .flat_map(|n| n.rel.iter())
        .filter(|e| e.1.1 != UNBOUNDED)
        .map(|(&u, e)| (u, e.1))
}

/// `(v, b)` for each kept `y − v ≤ b`.
fn kept_from(m: &Terms, y: Term) -> impl Iterator<Item = (Term, i128)> + Clone + '_ {
    (m.get(&y).into_iter())
        .flat_map(|n| n.rel.iter())
        .filter(|e| e.1.0 != UNBOUNDED)
        .map(|(&v, e)| (v, e.0))
}

/// What adding `x − y ≤ c` to closed `m` changes (`Facts::add_le`): the bounds against `0` it
/// tightens (`u − 0`, `0 − v`) and the kept bounds `u − v` it tightens, for each `u − x ≤ a`
/// with `x` itself at 0 and each kept bound into `x`, and each `y − v ≤ b` likewise; through
/// `0`, only the bounds against `0` take part. A bound it tightens only through `0` is not kept,
/// and a kept one the new bounds against `0` imply is `prune_implied`'s.
type Closing = (
    Vec<(Term, i128)>,
    Vec<(Term, i128)>,
    Vec<(Term, Term, i128)>,
);

fn closing(m: &Terms, x: Term, y: Term, c: i128) -> Closing {
    let srcs = std::iter::once((x, 0)).filter(|_| x != Term::Zero);
    let srcs = srcs.chain(kept_into(m, x));
    let tgts = std::iter::once((y, 0)).filter(|_| y != Term::Zero);
    let tgts = tgts.chain(kept_from(m, y));
    let finite = |b: i128| Some(b).filter(|&b| b != UNBOUNDED);
    let a0 = if x == Term::Zero {
        Some(0)
    } else {
        finite(down(m, x))
    };
    let b0 = if y == Term::Zero {
        Some(0)
    } else {
        finite(up(m, y))
    };
    // In `srcs` and `tgts` order.
    let ups: Vec<(Term, i128)> = (b0.into_iter())
        .flat_map(|b0| srcs.clone().map(move |(u, a)| (u, a + c + b0)))
        .filter(|&(u, n)| n < up(m, u))
        .collect();
    let downs: Vec<(Term, i128)> = (a0.into_iter())
        .flat_map(|a0| tgts.clone().map(move |(v, b)| (v, a0 + c + b)))
        .filter(|&(v, n)| n < down(m, v))
        .collect();
    let mut rels = Vec::new();
    let mut up_at = ups.iter().peekable();
    for (u, a) in srcs {
        let u_up = up_at
            .next_if(|e| e.0 == u)
            .map_or_else(|| up(m, u), |e| e.1);
        let mut down_at = downs.iter().peekable();
        for (v, b) in tgts.clone() {
            let v_down = down_at
                .next_if(|e| e.0 == v)
                .map_or_else(|| down(m, v), |e| e.1);
            let n = a + c + b;
            if u != v && n < sum(u_up, v_down) && n < get(m, u, v) {
                rels.push((u, v, n));
            }
        }
    }
    (ups, downs, rels)
}

/// The head's bounds against `0` and disequalities that the back edge entails (`Facts::widen`).
fn kept_against_zero(h: &Terms, b: &Terms) -> Terms {
    let out = h.iter().filter_map(|(&t, n)| {
        let k = TermFacts {
            up: if up(b, t) <= n.up { n.up } else { UNBOUNDED },
            down: if down(b, t) <= n.down {
                n.down
            } else {
                UNBOUNDED
            },
            rel: Related::default(),
            ne: (n.ne.iter().copied())
                .filter(|&k| b.get(&t).is_some_and(|m| m.entails_ne(k)))
                .collect(),
            dne: (n.dne.iter().copied())
                .filter(|&(u, c)| dne_holds(b, t, u, c))
                .collect(),
        };
        (!k.is_empty()).then_some((t, k))
    });
    out.collect()
}

/// The head `h`'s bounds between two terms that the back edge `b` entails and
/// `kept_against_zero` does not imply (`Facts::widen`), or one path's that the other entails
/// (`Facts::join_terms`). A bound the head holds through `0` the back edge entails through `0`
/// exactly when `α(u) ≤ β(v)`, `α(u)` how far the back edge's `u − 0` exceeds the head's and
/// `β(v)` how far its `0 − v` falls below, and it is not implied when `α(u) > 0` or `β(v) < 0`;
/// so per term these partners are a range of the terms sorted by `β` (or `α`), counted by
/// binary search, and only kept bounds are checked one by one. A term whose facts `b` holds as
/// `h` does has `α` and `β` 0 where finite, so it lies in no such range and counts at most its
/// own kept bounds: only those are checked, and only the others' ranges are sorted.
struct Relations<'a> {
    h: &'a Terms,
    b: &'a Terms,
    /// The terms of `h` whose facts `b` does not hold as `h` does, in term order.
    changed: Vec<Term>,
    /// `α` and `β` of each changed term that has one, sorted.
    alphas: Vec<(i128, Term)>,
    betas: Vec<(i128, Term)>,
}

impl<'a> Relations<'a> {
    fn new(h: &'a Terms, b: &'a Terms) -> Relations<'a> {
        let changed = (h.iter()).filter(|&(t, n)| b.get(t) != Some(n));
        let mut r = Relations {
            h,
            b,
            changed: changed.map(|(&t, _)| t).collect(),
            alphas: Vec::new(),
            betas: Vec::new(),
        };
        let sorted = |f: &dyn Fn(Term) -> Option<i128>| {
            let mut s: Vec<(i128, Term)> = (r.changed.iter())
                .filter_map(|&t| Some((f(t)?, t)))
                .collect();
            s.sort_unstable();
            s
        };
        (r.alphas, r.betas) = (sorted(&|t| r.alpha(t)), sorted(&|t| r.beta(t)));
        r
    }

    fn alpha(&self, t: Term) -> Option<i128> {
        let (x, y) = (up(self.h, t), up(self.b, t));
        (x != UNBOUNDED && y != UNBOUNDED).then(|| y - x)
    }

    fn beta(&self, t: Term) -> Option<i128> {
        let (x, y) = (down(self.h, t), down(self.b, t));
        (x != UNBOUNDED && y != UNBOUNDED).then(|| x - y)
    }

    fn through_zero(&self, u: Term, v: Term) -> bool {
        matches!((self.alpha(u), self.beta(v)), (Some(a), Some(z)) if a <= z && (a > 0 || z < 0))
    }

    /// The bound `u − v ≤ c` among them, if there is one.
    fn entailed(&self, u: Term, v: Term) -> Option<i128> {
        let (h, b) = (self.h, self.b);
        let c = get(h, u, v);
        let up_k = if up(b, u) <= up(h, u) {
            up(h, u)
        } else {
            UNBOUNDED
        };
        let down_k = if down(b, v) <= down(h, v) {
            down(h, v)
        } else {
            UNBOUNDED
        };
        (c != UNBOUNDED && get(b, u, v) <= c && c < sum(up_k, down_k)).then_some(c)
    }

    /// The indices of `betas` with `through_zero(u, v)`.
    fn outs(&self, u: Term) -> std::ops::Range<usize> {
        let Some(a) = self.alpha(u) else {
            return 0..0;
        };
        let lo = self.betas.partition_point(|e| e.0 < a);
        lo..if a > 0 {
            self.betas.len()
        } else {
            self.betas.partition_point(|e| e.0 < 0)
        }
    }

    /// The indices of `alphas` with `through_zero(u, v)`.
    fn ins(&self, v: Term) -> std::ops::Range<usize> {
        let upto = |k: i128| self.alphas.partition_point(|e| e.0 <= k);
        match self.beta(v) {
            None => 0..0,
            Some(z) if z < 0 => 0..upto(z),
            Some(z) => upto(0)..upto(z),
        }
    }

    /// The terms either path keeps a bound of `t` to (`out`), or from, in term order.
    fn kept_ones(&self, t: Term, out: bool) -> Vec<Term> {
        let mut s: Vec<Term> =
            (partners(self.h, t, Some(out)).chain(partners(self.b, t, Some(out)))).collect();
        s.sort_unstable();
        s.dedup();
        s
    }

    /// How many of them are `t − u` (`out`), or `u − t`.
    fn count(&self, t: Term, out: bool) -> usize {
        let range = if out { self.outs(t) } else { self.ins(t) };
        let (mut add, mut sub) = (0, usize::from(self.through_zero(t, t)));
        for u in self.kept_ones(t, out) {
            let (x, y) = if out { (t, u) } else { (u, t) };
            sub += usize::from(self.through_zero(x, y));
            add += usize::from(self.entailed(x, y).is_some());
        }
        range.len() + add - sub
    }

    /// How many of `t`'s, counted as `count` does, `back`, the relations of `b` that `h` entails,
    /// has too, so with the same constant: those through `0` where `α = β`, not 0.
    fn shared(&self, back: &Relations, t: Term, out: bool) -> usize {
        let (at, s) = match out {
            true => (self.alpha(t), &self.betas),
            false => (self.beta(t), &self.alphas),
        };
        let equal = |u: Term, v: Term| self.through_zero(u, v) && back.through_zero(u, v);
        let range = at.filter(|&k| k != 0).map_or(0, |k| {
            s.partition_point(|e| e.0 <= k) - s.partition_point(|e| e.0 < k)
        });
        let (mut add, mut sub) = (0, usize::from(equal(t, t)));
        for u in self.kept_ones(t, out) {
            let (x, y) = if out { (t, u) } else { (u, t) };
            sub += usize::from(equal(x, y));
            add += usize::from(self.entailed(x, y).is_some() && back.entailed(x, y).is_some());
        }
        range + add - sub
    }

    /// The terms of `h` with more than `RELATED_CAP` bounds either way by `count`, in term
    /// order. An unchanged term's count is at most its kept bounds either way.
    fn over(&self, count: impl Fn(Term, bool) -> usize) -> Vec<Term> {
        (self.h.iter())
            .filter(|(t, n)| has(&self.changed, **t) || n.rel.len() > RELATED_CAP)
            .map(|(&t, _)| t)
            .filter(|&t| count(t, true) > RELATED_CAP || count(t, false) > RELATED_CAP)
            .collect()
    }

    /// Them all, but none of a term of `demoted`, in term order.
    fn list(&self, demoted: &[Term]) -> Vec<(Term, Term, i128)> {
        let h = self.h;
        let mut kept = Vec::new();
        for &u in h.keys().filter(|&&u| !has(demoted, u)) {
            if !has(&self.changed, u) {
                // Its kept bounds are `kept_ones`: `b` has the same, in term order.
                for v in partners(h, u, Some(true)) {
                    if !has(demoted, v)
                        && let Some(c) = self.entailed(u, v)
                    {
                        kept.push((u, v, c));
                    }
                }
                continue;
            }
            let own = self.kept_ones(u, true);
            for &(_, v) in &self.betas[self.outs(u)] {
                if v != u && !has(&own, v) && !has(demoted, v) {
                    kept.push((u, v, sum(up(h, u), down(h, v))));
                }
            }
            for v in own {
                if !has(demoted, v)
                    && let Some(c) = self.entailed(u, v)
                {
                    kept.push((u, v, c));
                }
            }
        }
        kept.sort_unstable();
        kept
    }
}

/// A loop head's bounds between two terms that the back edge entails, in term order, but none of
/// a term with more than `RELATED_CAP` of them either way.
fn kept_relations(h: &Terms, b: &Terms) -> Vec<(Term, Term, i128)> {
    let r = Relations::new(h, b);
    r.list(&r.over(|t, out| r.count(t, out)))
}

/// Each path's bounds between two terms that the other entails, in term order, but none of a term
/// that has more than `RELATED_CAP` either way in the two together, one both give counted once.
fn joined_relations(x: &Terms, y: &Terms) -> [Vec<(Term, Term, i128)>; 2] {
    let (r, s) = (Relations::new(x, y), Relations::new(y, x));
    let together = |t: Term, out: bool| r.count(t, out) + s.count(t, out) - r.shared(&s, t, out);
    let mut demoted = r.over(together);
    demoted.extend(s.over(together));
    demoted.sort_unstable();
    [r.list(&demoted), s.list(&demoted)]
}

/// The terms whose facts `x` and `y` do not hold alike (an entry in one alone, or two entries
/// that differ), with every term a kept bound or disequality of either relates to one of them,
/// transitively; in term order. Their join (`Facts::join_terms`) changes no other term.
fn apart(x: &Terms, y: &Terms) -> Vec<Term> {
    let mut todo = Vec::new();
    let (mut xs, mut ys) = (x.0.iter().peekable(), y.0.iter().peekable());
    loop {
        match (xs.peek(), ys.peek()) {
            (Some((t, n)), Some((u, m))) if t == u => {
                if n != m {
                    todo.push(*t);
                }
                xs.next();
                ys.next();
            }
            (Some((t, _)), Some((u, _))) if t < u => {
                todo.push(*t);
                xs.next();
            }
            (_, Some((u, _))) => {
                todo.push(*u);
                ys.next();
            }
            (Some((t, _)), None) => {
                todo.push(*t);
                xs.next();
            }
            (None, None) => break,
        }
    }
    let mut seen: crate::fxhash::FxSet<Term> = todo.iter().copied().collect();
    while let Some(t) = todo.pop() {
        for n in [x.get(&t), y.get(&t)].into_iter().flatten() {
            let related = n.rel.keys().chain(n.dne.iter().map(|(u, _)| u));
            for &u in related {
                if seen.insert(u) {
                    todo.push(u);
                }
            }
        }
    }
    let mut out: Vec<Term> = seen.into_iter().collect();
    out.sort_unstable();
    out
}

/// The facts of one path. Invariant: closed (every bound implied by the others is present and
/// no tighter one is implied), in split normal form within `RELATED_CAP`, and naming no term in
/// `unstable`. Paths share both tables until one writes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Facts {
    terms: Rc<Terms>,
    /// The constraints are unsatisfiable: no run reaches this path, so it entails everything.
    infeasible: bool,
    /// Terms code may change behind this path's back (an `&mut` borrow taken, a closure that
    /// writes them made): no fact names them from then on. A non-integer local here stands for
    /// every field read through it.
    unstable: Rc<BTreeSet<Term>>,
}

impl Facts {
    /// The tightest `c` with `x − y ≤ c`, if one is known.
    pub(super) fn bound(&self, x: Term, y: Term) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        Some(get(&self.terms, x, y)).filter(|&c| c != UNBOUNDED)
    }

    /// Whether `x − y ≤ c` holds on every run reaching this path.
    pub(super) fn entails_le(&self, x: Term, y: Term, c: i128) -> bool {
        self.infeasible || self.bound(x, y).is_some_and(|b| b <= c)
    }

    /// Whether `a ≤ b + c` holds.
    pub(super) fn entails(&self, a: Affine, b: Affine, c: i128) -> bool {
        let ((x, cx), (y, cy)) = (a.parts(), b.parts());
        self.entails_le(x, y, c + cy - cx)
    }

    /// Whether `a ≠ k` holds, on terms equal to `a`'s too (`entails_differ`).
    pub(super) fn entails_ne(&self, a: Affine, k: i128) -> bool {
        self.entails_differ(a, Affine::constant(k))
    }

    /// Whether `atom` holds on every run reaching this path.
    pub(super) fn entails_atom(&self, atom: Atom) -> bool {
        match atom {
            Atom::Le(a, b) => self.entails(a, b, 0),
            Atom::Lt(a, b) => self.entails(a, b, -1),
            Atom::Eq(a, b) => self.entails(a, b, 0) && self.entails(b, a, 0),
            Atom::Ne(a, b) => self.entails_differ(a, b),
        }
    }

    /// Whether `a ≠ b` holds: on terms equal to theirs (`equals`), `a = x + …`, `b = y + …`, the
    /// bounds keep `x − y` off the difference, `x ≠ k`, or `x − y ≠ c` is recorded. The pair
    /// `(x, y)` of `a`'s and `b`'s own terms also answers whether the bounds order them.
    fn entails_differ(&self, a: Affine, b: Affine) -> bool {
        if self.infeasible {
            return true;
        }
        let ((x, cx), (y, cy)) = (a.parts(), b.parts());
        let m = &*self.terms;
        let ys = equals(m, y);
        for (p, dp) in equals(m, x) {
            for (q, dq) in ys.clone() {
                // `a − b = p − q + (cx + dp) − (cy + dq)`, apart from `0`.
                let k = cy + dq - cx - dp;
                let holds = match (p, q) {
                    _ if p == q => k != 0,
                    (_, Term::Zero) => m.get(&p).is_some_and(|n| n.entails_ne(k)),
                    (Term::Zero, _) => m.get(&q).is_some_and(|n| n.entails_ne(-k)),
                    _ => dne_holds(m, p, q, k),
                };
                if holds {
                    return true;
                }
            }
        }
        false
    }

    /// No run reaches this path. The facts become the one contradictory value, so loop
    /// iterations over an unreachable path compare equal and the fixpoint ends.
    fn contradict(&mut self) {
        self.infeasible = true;
        self.terms = Rc::default();
    }

    /// No run reaches this path: it entails everything.
    pub(super) fn is_infeasible(&self) -> bool {
        self.infeasible
    }

    pub(super) fn is_unstable(&self, t: Term) -> bool {
        self.unstable.contains(&t)
    }

    /// No fact, but the terms code may still change behind the path's back: what a path leaving
    /// this one starts from (`Flow::fork`). The closures and borrows that made them unstable
    /// outlive the jump.
    pub(super) fn unstable_only(&self) -> Facts {
        Facts {
            unstable: Rc::clone(&self.unstable),
            ..Facts::default()
        }
    }

    /// Adds `x − y ≤ c` and closes, then the cap.
    fn add_le(&mut self, x: Term, y: Term, c: i128) {
        let mut crowded = Vec::new();
        self.close_le(x, y, c, &mut crowded);
        self.cap(crowded);
    }

    /// Each of `crowded` past `RELATED_CAP` keeps only its bounds against `0`, all at once.
    fn cap(&mut self, crowded: Vec<Term>) {
        if !crowded.is_empty() && !self.infeasible {
            cap_related(Rc::make_mut(&mut self.terms), crowded);
        }
    }

    /// Adds `x − y ≤ c`, closes and tightens (`tighten`); `crowded` gains the terms the cap
    /// must look at.
    fn close_le(&mut self, x: Term, y: Term, c: i128, crowded: &mut Vec<Term>) {
        let mut touched = Vec::new();
        self.close_one(x, y, c, crowded, &mut touched);
        self.tighten(&touched, crowded);
    }

    /// Tightens each bound of `from`'s terms that a disequality sits on (`excluded`), and those
    /// of each term a tightening changes, until none sits on one: the facts then hold every
    /// bound their integer closure gives, whatever order they arrived in.
    fn tighten(&mut self, from: &[Term], crowded: &mut Vec<Term>) {
        let (mut found, mut touched) = (Vec::new(), Vec::new());
        for &t in from {
            excluded(&self.terms, t, &mut found);
        }
        while let Some((x, y, c)) = found.pop() {
            self.close_one(x, y, c, crowded, &mut touched);
            for t in touched.drain(..) {
                excluded(&self.terms, t, &mut found);
            }
        }
    }

    /// `tighten` from `t`, then the cap.
    fn tighten_at(&mut self, t: Term) {
        let mut crowded = Vec::new();
        self.tighten(&[t], &mut crowded);
        self.cap(crowded);
    }

    /// `tighten` from every term a disequality is recorded of.
    fn tighten_all(&mut self, crowded: &mut Vec<Term>) {
        let differ = (self.terms.iter()).filter(|(_, n)| n.differs());
        let from: Vec<Term> = differ.map(|(&t, _)| t).collect();
        self.tighten(&from, crowded);
    }

    /// Adds `x − y ≤ c` and closes: `u − v ≤ (u − x) + c + (y − v)` for each `u` with a bound to
    /// `x` and `v` with one from `y` (`closing`); `crowded` gains the terms the cap must look at,
    /// `touched` each term a disequality is recorded of whose bounds changed.
    fn close_one(
        &mut self,
        x: Term,
        y: Term,
        c: i128,
        crowded: &mut Vec<Term>,
        touched: &mut Vec<Term>,
    ) {
        if self.infeasible || x == y && c >= 0 {
            return;
        }
        if x == y {
            return self.contradict();
        }
        let m = &*self.terms;
        let back = get(m, y, x);
        if back != UNBOUNDED && back + c < 0 {
            return self.contradict();
        }
        let fwd = get(m, x, y);
        if fwd != UNBOUNDED && fwd <= c {
            return;
        }
        // A bound against `0` (`x ≤ c`, `y ≥ −c`) of a term no kept bound leads into, or out of,
        // tightens that bound alone.
        let lone = match (x, y) {
            (_, Term::Zero) => kept_into(m, x).next().is_none().then_some((x, true)),
            (Term::Zero, _) => kept_from(m, y).next().is_none().then_some((y, false)),
            _ => None,
        };
        if let Some((t, out)) = lone {
            let m = Rc::make_mut(&mut self.terms);
            set_bound(m, t, out, c, touched);
            return prune_implied(m, t, out);
        }
        let (ups, downs, rels) = closing(m, x, y, c);
        let m = Rc::make_mut(&mut self.terms);
        for &(u, n) in &ups {
            set_bound(m, u, true, n, touched);
        }
        for &(v, n) in &downs {
            set_bound(m, v, false, n, touched);
        }
        for &(u, v, n) in &rels {
            if set_rel(m, u, v, n) {
                crowded.extend([u, v]);
            }
            if m.get(&u).is_some_and(|e| !e.dne.is_empty()) {
                touched.push(u);
            }
        }
        for &(u, _) in &ups {
            prune_implied(m, u, true);
        }
        for &(v, _) in &downs {
            prune_implied(m, v, false);
        }
    }

    /// Records that `a ≤ b + c` holds.
    fn assume_le(&mut self, a: Affine, b: Affine, c: i128) {
        let ((x, cx), (y, cy)) = (a.parts(), b.parts());
        if self.is_unstable(x) || self.is_unstable(y) {
            return;
        }
        self.add_le(x, y, c + cy - cx);
    }

    /// Records `t ≠ k`, then `tighten`s.
    fn assume_ne(&mut self, t: Term, k: i128) {
        self.record_ne(t, k);
        self.tighten_at(t);
    }

    /// Records `t ≠ k` of a stable term on a feasible path (`assume_dne` asks, an assignment
    /// copies only to a stable term, a join records what both its feasible paths name); past
    /// `NE_CAP`, the one farthest from `0` goes.
    fn record_ne(&mut self, t: Term, k: i128) {
        if (self.terms.get(&t)).is_some_and(|n| n.ne.binary_search(&k).is_ok()) {
            return;
        }
        let n = node_mut(Rc::make_mut(&mut self.terms), t);
        let at = n.ne.binary_search(&k).unwrap_err();
        n.ne.insert(at, k);
        cap_ne(&mut n.ne);
    }

    /// Records that `atom` holds on this path.
    pub(super) fn assume(&mut self, atom: Atom) {
        match atom {
            Atom::Le(a, b) => self.assume_le(a, b, 0),
            Atom::Lt(a, b) => self.assume_le(a, b, -1),
            Atom::Eq(a, b) => {
                self.assume_le(a, b, 0);
                self.assume_le(b, a, 0);
            }
            Atom::Ne(a, b) => {
                let ((x, cx), (y, cy)) = (a.parts(), b.parts());
                self.assume_dne(x, y, cy - cx);
            }
        }
    }

    /// Records `x − y ≠ c`: against `0` as `assume_ne`, between two terms in both their
    /// entries unless the bounds imply it; past `NE_CAP` a term's last in term order goes.
    fn assume_dne(&mut self, x: Term, y: Term, c: i128) {
        if self.infeasible || self.is_unstable(x) || self.is_unstable(y) {
            return;
        }
        match (x, y) {
            _ if x == y => {
                if c == 0 {
                    self.contradict();
                }
            }
            (t, Term::Zero) => self.assume_ne(t, c),
            (Term::Zero, t) => self.assume_ne(t, -c),
            _ if dne_holds(&self.terms, x, y, c) => {}
            _ => {
                set_dne(Rc::make_mut(&mut self.terms), x, y, c);
                self.tighten_at(x);
            }
        }
    }

    /// `lo ≤ t ≤ hi`: the range of `t`'s type. The kept bounds are closed, so a new bound
    /// against `0` reaches each other term through one of them at most (through `0` it gives
    /// nothing past that term's own bounds), and tightens no bound between two terms beyond what
    /// their bounds against `0` then give; contradictory facts show at `t` itself.
    pub(super) fn range(&mut self, t: Term, lo: i128, hi: i128) {
        if self.infeasible || self.is_unstable(t) {
            return;
        }
        let m = &*self.terms;
        let (old_up, old_down) = (up(m, t), down(m, t));
        let ups: Vec<(Term, i128)> = (hi < old_up)
            .then(|| std::iter::once((t, 0)).chain(kept_into(m, t)))
            .into_iter()
            .flatten()
            .map(|(u, a)| (u, a + hi))
            .filter(|&(u, c)| c < up(m, u))
            .collect();
        let downs: Vec<(Term, i128)> = (-lo < old_down)
            .then(|| std::iter::once((t, 0)).chain(kept_from(m, t)))
            .into_iter()
            .flatten()
            .map(|(v, b)| (v, b - lo))
            .filter(|&(v, c)| c < down(m, v))
            .collect();
        if ups.is_empty() && downs.is_empty() {
            return;
        }
        if sum(hi.min(old_up), (-lo).min(old_down)) < 0 {
            return self.contradict();
        }
        let m = Rc::make_mut(&mut self.terms);
        let mut touched = Vec::new();
        for &(u, c) in &ups {
            set_bound(m, u, true, c, &mut touched);
        }
        for &(v, c) in &downs {
            set_bound(m, v, false, c, &mut touched);
        }
        for &(u, _) in &ups {
            prune_implied(m, u, true);
        }
        for &(v, _) in &downs {
            prune_implied(m, v, false);
        }
        if !touched.is_empty() {
            let mut crowded = Vec::new();
            self.tighten(&touched, &mut crowded);
            self.cap(crowded);
        }
    }

    /// Forgets every fact about term `x`. Closure keeps every bound between the others that
    /// went through it.
    pub(super) fn kill(&mut self, x: Term) {
        debug_assert_ne!(x, Term::Zero, "`0` is no variable");
        if self.terms.contains_key(&x) {
            let m = Rc::make_mut(&mut self.terms);
            hand_on_dne(m, x);
            forget(m, x);
        }
    }

    /// Forgets every fact about each term `drop` accepts.
    pub(super) fn kill_where(&mut self, drop: impl Fn(Term) -> bool) {
        let doomed: Vec<Term> = self.terms.keys().copied().filter(|&t| drop(t)).collect();
        if !doomed.is_empty() {
            let m = Rc::make_mut(&mut self.terms);
            for t in doomed {
                hand_on_dne(m, t);
                forget(m, t);
            }
        }
    }

    /// Forgets every term `keep` rejects.
    pub(super) fn retain_terms(&mut self, keep: impl Fn(Term) -> bool) {
        self.kill_where(|t| !keep(t));
        if self.unstable.iter().any(|&t| !keep(t)) {
            Rc::make_mut(&mut self.unstable).retain(|&t| keep(t));
        }
    }

    /// Assumes every bound `other` knows between a ghost term numbered `from` or later and
    /// another term or a constant, `other` being the facts where arguments that change no term
    /// end: a ghost is a value no code changes, and no other term changed between the two
    /// points, so such a bound holds at both.
    pub(super) fn meet_ghosts(&mut self, other: &Facts, from: usize) {
        let new = |t: &Term| matches!(t, Term::Ghost(g) if *g >= from);
        let news: Vec<Term> = other.terms.keys().copied().filter(new).collect();
        if news.is_empty() {
            return;
        }
        let mut all: Vec<Term> = other.terms.keys().copied().collect();
        if !all.contains(&Term::Zero) {
            all.push(Term::Zero);
        }
        let value = |t: Term| match t {
            Term::Zero => Affine::constant(0),
            t => Affine::term(t),
        };
        for &x in &news {
            for &y in all.iter().filter(|&&y| y != x) {
                if let Some(c) = other.bound(x, y) {
                    self.assume(Atom::Le(value(x), value(y).plus(c)));
                }
                if let Some(c) = other.bound(y, x) {
                    self.assume(Atom::Le(value(y), value(x).plus(c)));
                }
            }
        }
    }

    /// Forgets every term naming a local `keep` rejects, or a field `fields` reads from one.
    pub(super) fn retain_locals(&mut self, fields: &FieldTerms, keep: impl Fn(usize) -> bool) {
        self.retain_terms(|t| match t {
            Term::Local(id) => keep(id),
            Term::Field(i) => keep(fields.path(i).root),
            Term::Zero | Term::Ghost(_) => true,
        });
    }

    /// `x` may change behind this path from now on: forget it and keep forgetting it.
    pub(super) fn unsettle(&mut self, x: Term) {
        self.kill(x);
        if !self.unstable.contains(&x) {
            Rc::make_mut(&mut self.unstable).insert(x);
        }
    }

    /// These facts with every term of `unstable` forgotten and recorded as unstable.
    fn settled(mut self, unstable: Rc<BTreeSet<Term>>) -> Facts {
        for &t in unstable.iter() {
            self.kill(t);
        }
        self.unstable = unstable;
        self
    }

    /// `x := v`, after which `x` holds a value of its type in `lo..=hi`. An assignment of
    /// `x + c` shifts what is known of `x`; any other forgets it first.
    pub(super) fn assign(&mut self, x: Term, v: Option<Affine>, (lo, hi): (i128, i128)) {
        match v {
            Some(Affine {
                term: Some(t),
                offset: c,
            }) if t == x => self.shift(x, c),
            _ => {
                self.kill(x);
                if let Some(v) = v
                    && !self.is_unstable(x)
                {
                    self.assume(Atom::Eq(Affine::term(x), v));
                    self.copy_differ(x, v);
                }
            }
        }
        if !self.is_unstable(x) {
            self.range(x, lo, hi);
        }
    }

    /// After `x = v` was assumed, `v = t + c`, `t` not `x`: `x ≠ k + c` for each `t ≠ k`
    /// recorded and `x − w ≠ d + c + e` for each `t − u ≠ d` and term `w` the facts pin `u` to
    /// (`u = w + e`, `equals`, read before any is recorded), so a join with a path where `x`
    /// differs from a term both name keeps it (clause 6), and a write to `t` leaves them.
    fn copy_differ(&mut self, x: Term, v: Affine) {
        let Some(n) = (v.term)
            .and_then(|t| self.terms.get(&t))
            .filter(|n| n.differs())
        else {
            return;
        };
        let mut ne = [0; NE_CAP];
        let kept = n.ne.len();
        ne[..kept].copy_from_slice(&n.ne);
        // Allocates only where `t` differs from another term.
        let dne: Vec<(Term, i128)> = (n.dne.iter())
            .flat_map(|&(u, d)| equals(&self.terms, u).map(move |(w, e)| (w, d + e)))
            .filter(|&(w, _)| w != x)
            .collect();
        for k in &ne[..kept] {
            self.assume_ne(x, k + v.offset);
        }
        for (w, d) in dne {
            self.assume_dne(x, w, d + v.offset);
        }
    }

    /// `x := x + c`.
    fn shift(&mut self, x: Term, c: i128) {
        if c == 0 || !self.terms.contains_key(&x) {
            return;
        }
        let by = |b: &mut i128, d: i128| {
            if *b != UNBOUNDED {
                *b += d;
            }
        };
        let m = Rc::make_mut(&mut self.terms);
        let n = node_mut(m, x);
        by(&mut n.up, c);
        by(&mut n.down, -c);
        for (o, i) in n.rel.values_mut() {
            by(o, c);
            by(i, -c);
        }
        for k in &mut n.ne {
            *k += c;
        }
        // `x − u ≠ k` was of the old `x`: of the new one it is `x − u ≠ k + c`.
        for (_, k) in &mut n.dne {
            *k += c;
        }
        let mut differ: Vec<Term> = n.dne.iter().map(|e| e.0).collect();
        differ.dedup();
        let others: Vec<Term> = n.rel.keys().copied().collect();
        for u in others {
            let (o, i) = node_mut(m, u).rel.get_mut(&x).expect("mirrored");
            by(o, -c);
            by(i, c);
        }
        for u in differ {
            for e in (node_mut(m, u).dne.iter_mut()).filter(|e| e.0 == x) {
                e.1 -= c;
            }
        }
    }

    /// The union of two paths' unstable terms.
    fn unstable_of(a: &Facts, b: &Facts) -> Rc<BTreeSet<Term>> {
        if a.unstable.is_superset(&b.unstable) {
            return Rc::clone(&a.unstable);
        }
        Rc::new(a.unstable.union(&b.unstable).copied().collect())
    }

    /// What holds on both paths: the bounds and disequalities of each that the other entails,
    /// which on closed facts is the weaker of each bound. The one operation behind every join,
    /// and, one way, behind a loop head's widening (`widen_terms`).
    pub(super) fn join(a: &Facts, b: &Facts) -> Facts {
        let unstable = Facts::unstable_of(a, b);
        let out = match (a.infeasible, b.infeasible) {
            (_, true) => a.clone(),
            (true, false) => b.clone(),
            (false, false) => {
                let out = Facts::apart_only(&a.terms, &b.terms, Facts::join_terms);
                debug_assert_eq!(out, Facts::join_terms(&a.terms, &b.terms), "sparse join");
                out
            }
        };
        out.settled(unstable)
    }

    /// `f`, the join of two tables or a loop head's widening, of `x` and `y` over the terms
    /// they do not share (`apart`) alone, each other term's facts taken from `x` as they are:
    /// no step of either reaches past the terms a kept bound or disequality relates, so the
    /// facts of a term `x` and `y` hold alike, and relate only to terms they also hold alike,
    /// are its result's.
    fn apart_only(x: &Rc<Terms>, y: &Rc<Terms>, f: fn(&Rc<Terms>, &Rc<Terms>) -> Facts) -> Facts {
        if Rc::ptr_eq(x, y) {
            return f(x, y);
        }
        let apart = apart(x, y);
        if apart.is_empty() {
            return Facts {
                terms: Rc::clone(x),
                ..Facts::default()
            };
        }
        if apart.len() >= x.len().max(y.len()) {
            return f(x, y);
        }
        let only = |m: &Terms| -> Rc<Terms> {
            let kept = (apart.iter()).filter_map(|t| m.get(t).map(|n| (*t, n.clone())));
            Rc::new(kept.collect())
        };
        let sub = f(&only(x), &only(y));
        if sub.infeasible {
            return sub;
        }
        let shared = (x.iter()).filter(|(t, _)| !has(&apart, **t));
        let mut terms = Vec::with_capacity(x.len() + sub.terms.len());
        let mut joined = sub.terms.iter().peekable();
        for (&t, n) in shared {
            while let Some((&u, m)) = joined.next_if(|(u, _)| **u < t) {
                terms.push((u, m.clone()));
            }
            terms.push((t, n.clone()));
        }
        terms.extend(joined.map(|(&u, m)| (u, m.clone())));
        Facts {
            terms: Rc::new(ByTerm(terms)),
            ..Facts::default()
        }
    }

    /// The join of two feasible paths' tables.
    fn join_terms(x: &Rc<Terms>, y: &Rc<Terms>) -> Facts {
        if Rc::ptr_eq(x, y) {
            return Facts {
                terms: Rc::clone(x),
                ..Facts::default()
            };
        }
        let mut crowded = Vec::new();
        let [first, second] = joined_relations(x, y);
        let mut out = Facts {
            terms: Rc::new(kept_against_zero(x, y)),
            ..Facts::default()
        };
        for (u, v, c) in first {
            out.close_le(u, v, c, &mut crowded);
        }
        for (&t, n) in kept_against_zero(y, x).iter() {
            if n.up != UNBOUNDED {
                out.close_le(t, Term::Zero, n.up, &mut crowded);
            }
            if n.down != UNBOUNDED {
                out.close_le(Term::Zero, t, n.down, &mut crowded);
            }
            for &k in &n.ne {
                out.record_ne(t, k);
            }
            // Both paths entail it: kept as `kept_against_zero` keeps the other path's, whatever
            // the joined bounds come to imply.
            for &(u, c) in &n.dne {
                set_dne(Rc::make_mut(&mut out.terms), t, u, c);
            }
        }
        for (u, v, c) in second {
            out.close_le(u, v, c, &mut crowded);
        }
        // Each uncapped path is tightened, and their join keeps the weaker of each bound, which
        // no disequality both entail sits on: it needs no tightening (past a cap it proves less).
        out.cap(crowded);
        out
    }

    /// A loop head's widening of two feasible paths' tables: the facts of `h` that `b` entails,
    /// but none of a term with more than `RELATED_CAP` bounds either way, closed, tightened, then
    /// capped once, so the result is the same in any order. A kept bound the back edge does not
    /// entail is dropped, and the bound through `0` left in its place may be one a kept
    /// disequality sits on.
    fn widen_terms(h: &Rc<Terms>, b: &Rc<Terms>) -> Facts {
        let mut crowded = Vec::new();
        let mut out = Facts::default();
        if Rc::ptr_eq(h, b) {
            out.terms = Rc::clone(h);
        } else {
            out.terms = Rc::new(kept_against_zero(h, b));
            for (x, y, c) in kept_relations(h, b) {
                out.close_le(x, y, c, &mut crowded);
            }
        }
        out.tighten_all(&mut crowded);
        out.cap(crowded);
        out
    }

    /// The loop head's facts after a back edge `back`: those of `head` that `back` still
    /// entails, but none of a term with more than `RELATED_CAP` bounds either way (`widen_terms`).
    /// Bounds only weaken; that a loop's passes end is `widen_from`'s.
    pub(super) fn widen(head: &Facts, back: &Facts) -> Facts {
        // Contradictory facts differ in what they list, so keep the head's: else no fixpoint.
        if head.infeasible {
            return if back.infeasible {
                head.clone()
            } else {
                back.clone()
            };
        }
        let unstable = Facts::unstable_of(head, back);
        let out = if back.infeasible {
            Facts {
                terms: Rc::clone(&head.terms),
                ..Facts::default()
            }
        } else {
            let (h, b) = (&head.terms, &back.terms);
            let out = Facts::apart_only(h, b, Facts::widen_terms);
            debug_assert_eq!(out, Facts::widen_terms(h, b), "sparse widening");
            out
        };
        out.settled(unstable)
    }

    /// `widen(head, back)` in a loop entered with `entry`, `head` the closure of some of
    /// `entry`'s facts: again the closure of some of them, those `head` and `back` both entail.
    /// A bound `widen` drops leaves the weaker one its neighbours still give, a constant `entry`
    /// never held; kept as a fact of its own once those neighbours go, it weakens again at every
    /// pass, and the head goes on down for good. Drawn from `entry`'s facts, of which each pass
    /// that changes the head drops one, the head reaches its fixpoint.
    pub(super) fn widen_from(entry: &Facts, head: &Facts, back: &Facts) -> Facts {
        let kept = Facts::widen(head, back);
        if head.infeasible || back.infeasible || kept.terms == head.terms || head == entry {
            return kept;
        }
        Facts::widen(entry, &Facts::join(head, back))
    }

    /// The facts as comparisons, for `--explain` and diagnostics.
    pub(super) fn describe(&self, name: &dyn Fn(Term) -> String) -> Vec<String> {
        if self.infeasible {
            return vec!["unreachable (contradictory facts)".into()];
        }
        let term = |t: Term| match t {
            Term::Zero => "0".to_string(),
            t => name(t),
        };
        let all: Vec<Term> = std::iter::once(Term::Zero)
            .chain(self.terms.keys().copied())
            .collect();
        let mut out = Vec::new();
        for &x in &all {
            for &y in &all {
                let c = if x == y {
                    UNBOUNDED
                } else {
                    get(&self.terms, x, y)
                };
                if c == UNBOUNDED {
                    continue;
                }
                out.push(match (x, y) {
                    (_, Term::Zero) => format!("{} <= {c}", term(x)),
                    (Term::Zero, _) => format!("{} >= {}", term(y), -c),
                    _ if c == 0 => format!("{} <= {}", term(x), term(y)),
                    _ if c < 0 => format!("{} <= {} - {}", term(x), term(y), -c),
                    _ => format!("{} <= {} + {c}", term(x), term(y)),
                });
            }
        }
        for (&t, n) in self.terms.iter() {
            for k in &n.ne {
                out.push(format!("{} != {k}", name(t)));
            }
            for &(u, c) in n.dne.iter().filter(|e| t < e.0) {
                out.push(match c {
                    0 => format!("{} != {}", name(t), name(u)),
                    c if c < 0 => format!("{} != {} - {}", name(t), name(u), -c),
                    c => format!("{} != {} + {c}", name(t), name(u)),
                });
            }
        }
        out
    }

    /// Every term other than `Zero` some fact names.
    pub(super) fn named(&self) -> impl Iterator<Item = Term> + '_ {
        self.terms.keys().copied()
    }

    /// Every field term some fact names.
    pub(super) fn named_fields(&self) -> impl Iterator<Item = Term> + '_ {
        (self.terms.range(Term::Field(0), Term::Ghost(0))).map(|(&t, _)| t)
    }
}

#[cfg(test)]
impl Facts {
    /// Panics unless the representation invariant holds: kept bounds mirrored and tighter than
    /// through `0`, the caps kept, no empty entry, contradictory facts the one value, and no
    /// unstable term named.
    pub(super) fn assert_canonical(&self) {
        let m = &*self.terms;
        assert!(
            !self.infeasible || m.0.is_empty(),
            "contradictory facts name terms"
        );
        for t in self.unstable.iter() {
            assert!(m.get(t).is_none(), "unstable {t:?} named");
        }
        for (&t, n) in m.iter() {
            assert!(
                t != Term::Zero && *n != TermFacts::EMPTY && !n.over_cap(),
                "{t:?}: {n:?}"
            );
            assert!(
                n.ne.len() <= NE_CAP && n.ne.is_sorted() && !n.ne.windows(2).any(|w| w[0] == w[1])
            );
            assert!(n.dne.len() <= NE_CAP && n.dne.is_sorted());
            assert!(!n.dne.windows(2).any(|w| w[0] == w[1]));
            for &(u, c) in &n.dne {
                let w = m.get(&u).expect("a disequality's other term has facts");
                assert!(u != t && u != Term::Zero, "{t:?} − {u:?} ≠ {c}");
                assert!(
                    w.dne.binary_search(&(t, -c)).is_ok(),
                    "{t:?} and {u:?} disagree"
                );
            }
            for (&u, &(o, i)) in n.rel.iter() {
                let w = m.get(&u).expect("a kept bound's other term has facts");
                assert!(u != t && u != Term::Zero && (o, i) != (UNBOUNDED, UNBOUNDED));
                assert_eq!(w.rel.get(&t), Some(&(i, o)), "{t:?} and {u:?} disagree");
                assert!(
                    o == UNBOUNDED || o < sum(n.up, w.down),
                    "{t:?} − {u:?} ≤ {o} implied"
                );
                assert!(
                    i == UNBOUNDED || i < sum(w.up, n.down),
                    "{u:?} − {t:?} ≤ {i} implied"
                );
            }
        }
    }

    /// Panics if a recorded disequality sits on a bound (`tighten`), which only a cap leaves.
    pub(super) fn assert_tight(&self) {
        let mut found = Vec::new();
        for &t in self.terms.keys() {
            excluded(&self.terms, t, &mut found);
        }
        assert!(found.is_empty(), "untightened {found:?} in {self:?}");
    }

    /// The join over the terms two feasible paths do not share and the join over every term
    /// (`apart_only`, `join_terms`); `None` where either path is contradictory.
    pub(super) fn joins(a: &Facts, b: &Facts) -> Option<(Facts, Facts)> {
        (!a.infeasible && !b.infeasible).then(|| {
            let apart = Facts::apart_only(&a.terms, &b.terms, Facts::join_terms);
            (apart, Facts::join_terms(&a.terms, &b.terms))
        })
    }

    /// `joins` for a loop head's widening (`widen_terms`).
    pub(super) fn widens(head: &Facts, back: &Facts) -> Option<(Facts, Facts)> {
        (!head.infeasible && !back.infeasible).then(|| {
            let (h, b) = (&head.terms, &back.terms);
            (
                Facts::apart_only(h, b, Facts::widen_terms),
                Facts::widen_terms(h, b),
            )
        })
    }

    /// The terms `apart` finds between two paths.
    pub(super) fn apart_terms(a: &Facts, b: &Facts) -> Vec<Term> {
        apart(&a.terms, &b.terms)
    }
}

/// The values of an integer type a fact may assume, and the narrowest bounds an operation must
/// stay inside on every supported target. They differ only for `isize`/`usize`, whose width is
/// 64 bits on every backend but at least 32 by the target floor (systems.md §1.1).
#[derive(Clone, Copy, Debug)]
pub(super) struct IntRange {
    pub(super) assume: (i128, i128),
    pub(super) require: (i128, i128),
    /// The width every supported target gives the type, which `require` spans.
    pub(super) bits: u32,
    /// The width varies by target: a bound beyond `require` holds only relative to a term.
    pub(super) target_width: bool,
}

pub(super) fn int_range(ty: &Ty) -> Option<IntRange> {
    let (assume, bits, signed) = match ty {
        Ty::Int => ((i64::MIN as i128, i64::MAX as i128), 64, true),
        Ty::Fixed(it) => {
            let floor = match it {
                IntTy::Isize | IntTy::Usize => 32,
                _ => it.bits(),
            };
            ((it.min_val(), it.max_val()), floor, it.signed())
        }
        _ => return None,
    };
    let require = if signed {
        (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    } else {
        (0, (1 << bits) - 1)
    };
    Some(IntRange {
        assume,
        require,
        bits,
        target_width: require != assume,
    })
}

/// A field read through a path from a local: `v.len`, `v.a.b`, `(*p).len`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct FieldPath {
    pub(super) root: usize,
    pub(super) path: Vec<Step>,
    /// The path passes through a borrow, so the storage is not the root's own: code writing
    /// through any borrow may reach it.
    pub(super) deref: bool,
}

/// The returns of a function body (R-EnsureFact): the blocks whose tails it returns (the
/// body's, and those of a tail `if`'s branches or a tail block, so each is judged on its own
/// path), the bodies of a tail `match`'s arms it returns, each judged where its arm ends, and
/// what they are judged by.
#[derive(Clone, Debug, Default)]
pub(super) struct Ensured {
    pub(super) tails: Vec<BlockId>,
    pub(super) arms: Vec<ExprId>,
    pub(super) returns: Returns,
}

/// What a body's returns are judged by: the result facts it declares (none: a body or
/// closure declaring none), and the ghost term each parameter path they name held at entry.
#[derive(Clone, Debug, Default)]
pub(super) struct Returns {
    pub(super) atoms: Vec<Ensure>,
    pub(super) entry: Vec<(Vec<String>, Affine)>,
}

impl Ensured {
    /// Whether `b`'s tail is what this function returns. Only a body whose returns are judged
    /// by declared atoms has any.
    pub(super) fn returns_from(&self, b: BlockId) -> bool {
        self.tails.contains(&b)
    }

    /// Whether `match` arm body `e` is what this function returns.
    pub(super) fn returns_arm(&self, e: ExprId) -> bool {
        self.arms.contains(&e)
    }

    /// For tail `t` of a block whose tail is returned: whether its value is a block's tail or
    /// a `match` arm's, each then judged where it ends (`returns_from`, `returns_arm`).
    pub(super) fn delegate(&mut self, t: &Expr) -> bool {
        match &t.kind {
            ExprKind::If(_, a, b) => self.tails.extend([a.id, b.id]),
            ExprKind::Block(b) => self.tails.push(b.id),
            ExprKind::Match { arms, .. } => self.arms.extend(arms.iter().map(|a| a.body.id)),
            _ => return false,
        }
        true
    }
}

/// What a call's result facts say of one subject (R-EnsureFact clauses 4, 5): its result
/// (`variant` `None`), bound by the call itself, or the payload a result of `variant` holds,
/// bound only where a `match` arm of that variant binds it. A ghost term per path of it the
/// atoms name, and the atoms over those ghosts.
#[derive(Clone, Debug)]
pub(super) struct Subject {
    pub(super) variant: Option<String>,
    pub(super) ghosts: Vec<(Vec<String>, Term)>,
    pub(super) atoms: Vec<Atom>,
}

impl Subject {
    /// The ghost term of the subject's path `fields`, when an atom names it.
    pub(super) fn ghost(&self, fields: &[String]) -> Option<Term> {
        (self.ghosts.iter().find(|(p, _)| p == fields)).map(|&(_, g)| g)
    }
}

/// The elements `lo..hi` of the storage nodes `of` an `Element` node stands for, or of the
/// storage at the fields `within` of each; `at`, where in that storage they lie, by the loans
/// they were lent through (`Checker::element_spots`).
#[derive(Clone, Debug)]
pub(super) struct ElementRange {
    /// The bounds count from the first element of `of`, or, where the slice they index starts
    /// nobody says where in it, from that slice's own, told by the loans that say so
    /// (`Loan::unplaced`): bounds of two slices say nothing of each other (`same_start`).
    pub(super) starts: BTreeSet<usize>,
    /// The loan that stands for the range where a loop's pass forgets its bounds.
    pub(super) site: Option<usize>,
    pub(super) of: BTreeSet<usize>,
    pub(super) within: Rc<[path::Step]>,
    pub(super) at: Rc<[loanstate::Spot]>,
    pub(super) lo: Affine,
    pub(super) hi: Affine,
}

impl ElementRange {
    /// A start no loan here tells, the same as none.
    pub(super) const LOST: usize = usize::MAX;

    /// Whether the bounds of both count from one element.
    pub(super) fn same_start(&self, other: &ElementRange) -> bool {
        self.starts == other.starts && !self.starts.contains(&Self::LOST)
    }
}

/// The field terms of one code unit, numbered as `Term::Field` names them, with their types.
#[derive(Default)]
pub(super) struct FieldTerms {
    terms: Vec<(FieldPath, Ty)>,
    ids: crate::fxhash::FxMap<FieldPath, usize>,
}

impl FieldTerms {
    /// Field path `p` of type `ty` as a term, numbered at its first use.
    pub(super) fn intern(&mut self, p: FieldPath, ty: Cow<'_, Ty>) -> Term {
        if let Some(&id) = self.ids.get(&p) {
            return Term::Field(id);
        }
        let id = self.terms.len();
        self.ids.insert(p.clone(), id);
        self.terms.push((p, ty.into_owned()));
        Term::Field(id)
    }

    /// The path field term `i` reads.
    pub(super) fn path(&self, i: usize) -> &FieldPath {
        &self.terms[i].0
    }

    /// The type of field term `i`.
    pub(super) fn ty(&self, i: usize) -> &Ty {
        &self.terms[i].1
    }
}
