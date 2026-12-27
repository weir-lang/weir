//! `Facts` against a brute-force model of three locals in -3..=3, and against decision 411's
//! dense matrix with its caps.

use super::super::factstate::{Affine, Atom, Facts, RELATED_CAP, Term};
use hegel::generators as gs;
use hegel::{HealthCheck, TestCase};

const BOX: std::ops::RangeInclusive<i128> = -3..=3;

#[derive(Clone, Debug)]
enum Step {
    Assume(Atom),
    Assign(usize, Option<Affine>),
    Kill(usize),
    Branch(Vec<Step>, Vec<Step>),
    /// A loop whose head widens to a fixpoint (`check_loop`); it may run its body any number
    /// of times.
    Loop(Vec<Step>),
}

type Point = [i128; 3];
type Models = std::collections::BTreeSet<Point>;

fn draw_affine(tc: &TestCase) -> Affine {
    if tc.draw(gs::booleans()) {
        let id = tc.draw(gs::integers::<usize>().max_value(2));
        Affine::local(id).plus(tc.draw(gs::integers::<i128>().min_value(-2).max_value(2)))
    } else {
        Affine::constant(tc.draw(gs::integers::<i128>().min_value(-3).max_value(3)))
    }
}

fn draw_atom(tc: &TestCase, ne: bool) -> Atom {
    let (a, b) = (draw_affine(tc), draw_affine(tc));
    match tc.draw(gs::integers::<u8>().max_value(if ne { 3 } else { 2 })) {
        0 => Atom::Le(a, b),
        1 => Atom::Lt(a, b),
        2 => Atom::Eq(a, b),
        _ => Atom::Ne(a, b),
    }
}

/// `full` allows `Ne`, assignments, kills, branches and loops; otherwise only `Le`/`Lt`/`Eq`
/// assumes.
fn draw_steps(tc: &TestCase, max_len: usize, depth: u32, full: bool) -> Vec<Step> {
    let n = tc.draw(gs::integers::<usize>().min_value(1).max_value(max_len));
    (0..n)
        .map(|_| {
            if !full {
                return Step::Assume(draw_atom(tc, false));
            }
            let id = tc.draw(gs::integers::<usize>().max_value(2));
            match tc.draw(gs::integers::<u8>().max_value(5)) {
                0 | 1 => Step::Assume(draw_atom(tc, true)),
                2 if tc.draw(gs::booleans()) => Step::Assign(id, Some(draw_affine(tc))),
                2 => Step::Assign(id, None),
                3 => Step::Kill(id),
                4 if depth > 0 => {
                    Step::Branch(draw_steps(tc, 2, 0, true), draw_steps(tc, 2, 0, true))
                }
                5 if depth > 0 => Step::Loop(draw_steps(tc, 3, 0, true)),
                _ => Step::Assume(draw_atom(tc, true)),
            }
        })
        .collect()
}

fn box_points() -> Models {
    let mut m = Models::new();
    for a in BOX {
        for b in BOX {
            for c in BOX {
                m.insert([a, b, c]);
            }
        }
    }
    m
}

fn eval(a: Affine, p: &Point) -> i128 {
    match a.term {
        None | Some(Term::Zero) => a.offset,
        Some(Term::Local(id)) => p[id] + a.offset,
        Some(Term::Field(_) | Term::Ghost(_)) => unreachable!("the model's terms are locals"),
    }
}

fn term_val(t: Term, p: &Point) -> i128 {
    match t {
        Term::Zero => 0,
        Term::Local(id) => p[id],
        Term::Field(_) | Term::Ghost(_) => unreachable!("the model's terms are locals"),
    }
}

fn holds(atom: Atom, p: &Point) -> bool {
    match atom {
        Atom::Le(a, b) => eval(a, p) <= eval(b, p),
        Atom::Lt(a, b) => eval(a, p) < eval(b, p),
        Atom::Eq(a, b) => eval(a, p) == eval(b, p),
        Atom::Ne(a, b) => eval(a, p) != eval(b, p),
    }
}

/// The models after `id := v` (or `id := any` when `v` is `None`), keeping values in range.
fn assign_models(m: &Models, id: usize, v: Option<Affine>) -> Models {
    let mut out = Models::new();
    for p in m {
        match v {
            None => {
                for val in BOX {
                    let mut q = *p;
                    q[id] = val;
                    out.insert(q);
                }
            }
            Some(a) => {
                let val = eval(a, p);
                if BOX.contains(&val) {
                    let mut q = *p;
                    q[id] = val;
                    out.insert(q);
                }
            }
        }
    }
    out
}

fn run(steps: &[Step], mut f: Facts, mut m: Models) -> (Facts, Models) {
    for s in steps {
        match s {
            Step::Assume(atom) => {
                f.assume(*atom);
                m.retain(|p| holds(*atom, p));
            }
            Step::Assign(id, v) => {
                f.assign(Term::Local(*id), *v, (*BOX.start(), *BOX.end()));
                m = assign_models(&m, *id, *v);
            }
            Step::Kill(id) => {
                f.kill(Term::Local(*id));
                m = assign_models(&m, *id, None);
            }
            Step::Branch(a, b) => {
                let (fa, ma) = run(a, f.clone(), m.clone());
                let (fb, mb) = run(b, f, m);
                f = Facts::join(&fa, &fb);
                m = &ma | &mb;
            }
            Step::Loop(body) => {
                // The head's models: those entering and those each pass leaves, to a fixpoint.
                loop {
                    let (_, mb) = run(body, Facts::default(), m.clone());
                    let next = &m | &mb;
                    if next == m {
                        break;
                    }
                    m = next;
                }
                // The head's facts: widened until a pass leaves them unchanged (`check_loop`).
                let mut stable = false;
                let mut from = f.clone();
                for _ in 0..16 {
                    if from.is_infeasible() {
                        from = f.clone();
                    }
                    let (fb, _) = run(body, f.clone(), Models::new());
                    let head = Facts::widen_from(&from, &f, &fb);
                    stable = head == f;
                    f = head;
                    if stable {
                        break;
                    }
                }
                assert!(stable, "the head did not stabilise: {body:?}");
            }
        }
    }
    (f, m)
}

fn run_program(steps: &[Step]) -> (Facts, Models) {
    let mut f = Facts::default();
    for id in 0..3 {
        f.range(Term::Local(id), *BOX.start(), *BOX.end());
    }
    run(steps, f, box_points())
}

const TERMS: [Term; 4] = [Term::Zero, Term::Local(0), Term::Local(1), Term::Local(2)];

#[hegel::test(test_cases = 1000)]
fn facts_entail_only_what_every_model_satisfies(tc: TestCase) {
    let steps = draw_steps(&tc, 6, 1, true);
    let (f, m) = run_program(&steps);
    if m.is_empty() {
        return;
    }
    for x in TERMS {
        for y in TERMS {
            for c in -7..=7 {
                if f.entails_le(x, y, c) {
                    for p in &m {
                        let d = term_val(x, p) - term_val(y, p);
                        assert!(
                            d <= c,
                            "{steps:?}: entails {x:?} - {y:?} <= {c}, not at {p:?}"
                        );
                    }
                }
            }
        }
    }
    for id in 0..3 {
        for k in -4..=4 {
            if f.entails_ne(Affine::local(id), k) {
                for p in &m {
                    assert!(p[id] != k, "{steps:?}: entails x{id} != {k}, not at {p:?}");
                }
            }
        }
    }
    for x in 0..3 {
        for y in (0..3).filter(|&y| y != x) {
            for c in -4..=4 {
                let ne = Atom::Ne(Affine::local(x), Affine::local(y).plus(c));
                if f.entails_atom(ne) {
                    for p in &m {
                        assert!(
                            p[x] != p[y] + c,
                            "{steps:?}: entails x{x} != x{y} + {c}, not at {p:?}"
                        );
                    }
                }
            }
        }
    }
}

#[hegel::test(test_cases = 1000)]
fn facts_entail_every_difference_the_models_force(tc: TestCase) {
    let steps = draw_steps(&tc, 6, 0, false);
    let (f, m) = run_program(&steps);
    if m.is_empty() {
        return;
    }
    for x in TERMS {
        for y in TERMS {
            for c in -7..=7 {
                if m.iter().all(|p| term_val(x, p) - term_val(y, p) <= c) {
                    assert!(
                        f.entails_le(x, y, c),
                        "{steps:?}: every model has {x:?} - {y:?} <= {c}, facts do not entail it"
                    );
                }
            }
        }
    }
}

#[test]
fn widen_loop_stabilises() {
    let (i, n) = (0, 1);
    let mut head = Facts::default();
    for id in 0..3 {
        head.range(Term::Local(id), *BOX.start(), *BOX.end());
    }
    head.assign(
        Term::Local(i),
        Some(Affine::constant(0)),
        (*BOX.start(), *BOX.end()),
    );
    let mut stable = false;
    let entry = head.clone();
    for _ in 0..5 {
        let mut back = head.clone();
        back.assume(Atom::Lt(Affine::local(i), Affine::local(n)));
        back.assign(
            Term::Local(i),
            Some(Affine::local(i).plus(1)),
            (*BOX.start(), *BOX.end()),
        );
        let next = Facts::widen_from(&entry, &head, &back);
        if next == head {
            stable = true;
            break;
        }
        head = next;
    }
    assert!(stable, "widen did not stabilise within 5 rounds");
    assert!(
        head.entails_le(Term::Zero, Term::Local(i), 0),
        "i >= 0 lost: {head:?}"
    );
}

// -----------------------------------------------------------------------------------------
// `Facts` against decision 411's dense matrix, and the caps against a witness.

const UNB: i128 = i128::MAX;

fn sum(a: i128, b: i128) -> i128 {
    if a == UNB || b == UNB { UNB } else { a + b }
}

/// The fragment as decision 411 built it: one dense closed matrix over the terms named, the
/// disequalities beside it, no cap. `Facts` keeps the same facts in split normal form and
/// must agree with it wherever no cap applies; with `capped`, decision 565's cap on kept
/// bounds applied to the whole matrix after each assumption and once after a join or a
/// widened head (`Dense::cap`), it must agree always.
#[derive(Clone, Debug, Default)]
struct Dense {
    terms: Vec<Term>,
    m: Vec<i128>,
    ne: std::collections::BTreeSet<(Term, i128)>,
    /// `t − u ≠ c` between two terms, each kept in both directions (`(u, t, −c)` too).
    dne: std::collections::BTreeSet<(Term, Term, i128)>,
    infeasible: bool,
    /// Terms no fact names (`Facts::unsettle`).
    unstable: std::collections::BTreeSet<Term>,
    capped: bool,
}

impl Dense {
    fn index(&self, t: Term) -> Option<usize> {
        self.terms.iter().position(|&u| u == t)
    }

    fn at(&self, i: usize, j: usize) -> i128 {
        self.m[i * self.terms.len() + j]
    }

    fn bound(&self, x: Term, y: Term) -> i128 {
        match (self.index(x), self.index(y)) {
            (Some(i), Some(j)) if i != j => self.at(i, j),
            _ => UNB,
        }
    }

    fn push(&mut self, t: Term) -> usize {
        let n = self.terms.len();
        let mut m = vec![UNB; (n + 1) * (n + 1)];
        for i in 0..n {
            m[i * (n + 1)..i * (n + 1) + n].copy_from_slice(&self.m[i * n..(i + 1) * n]);
        }
        self.m = m;
        self.terms.push(t);
        n
    }

    /// Keeps the terms `keep` accepts that keep a bound between them.
    fn retain(&mut self, keep: impl Fn(Term) -> bool) {
        let n = self.terms.len();
        let keep: Vec<bool> = self.terms.iter().map(|&t| keep(t)).collect();
        let bounded =
            |i: usize| (0..n).any(|j| keep[j] && (self.at(i, j) != UNB || self.at(j, i) != UNB));
        let kept: Vec<usize> = (0..n).filter(|&i| keep[i] && bounded(i)).collect();
        let m = (kept.iter())
            .flat_map(|&i| kept.iter().map(move |&j| (i, j)))
            .map(|(i, j)| self.at(i, j))
            .collect();
        self.terms = kept.iter().map(|&i| self.terms[i]).collect();
        self.m = m;
    }

    fn contradict(&mut self) {
        *self = Dense {
            infeasible: true,
            unstable: std::mem::take(&mut self.unstable),
            capped: self.capped,
            ..Dense::default()
        };
    }

    /// Decision 565's cap: each term with more than `RELATED_CAP` bounds `t − u`, or `u − t`,
    /// tighter than through `0` keeps only its bounds against `0`, all at once.
    fn cap(&mut self) {
        let n = self.terms.len();
        let z = self.index(Term::Zero);
        let against = |i: usize, out: bool| match z {
            Some(z) if z != i => self.at(if out { i } else { z }, if out { z } else { i }),
            _ => UNB,
        };
        let up: Vec<i128> = (0..n).map(|i| against(i, true)).collect();
        let down: Vec<i128> = (0..n).map(|i| against(i, false)).collect();
        let (mut outs, mut ins) = (vec![0; n], vec![0; n]);
        for i in 0..n {
            let row = &self.m[i * n..(i + 1) * n];
            for j in 0..n {
                if Some(i) != z && Some(j) != z && j != i && row[j] < sum(up[i], down[j]) {
                    outs[i] += 1;
                    ins[j] += 1;
                }
            }
        }
        for i in 0..n {
            if outs[i] > RELATED_CAP || ins[i] > RELATED_CAP {
                for j in 0..n {
                    if j != i && Some(j) != z {
                        self.m[i * n + j] = sum(up[i], down[j]);
                        self.m[j * n + i] = sum(up[j], down[i]);
                    }
                }
            }
        }
    }

    fn add_le(&mut self, x: Term, y: Term, c: i128) {
        if self.infeasible || x == y && c >= 0 {
            return;
        }
        if x == y {
            return self.contradict();
        }
        let back = self.bound(y, x);
        if back != UNB && back + c < 0 {
            return self.contradict();
        }
        let fwd = self.bound(x, y);
        if fwd != UNB && fwd <= c {
            return;
        }
        let ix = self.index(x).unwrap_or_else(|| self.push(x));
        let iy = self.index(y).unwrap_or_else(|| self.push(y));
        let n = self.terms.len();
        let z = self.index(Term::Zero);
        // A tighter bound against `0` only lowers the counts `cap` compares.
        let mut related = false;
        // `(y − x) + c >= 0` (else contradictory), so row `iy` gains nothing: copy it once.
        let from_y: Vec<i128> = self.m[iy * n..(iy + 1) * n].to_vec();
        for u in 0..n {
            let ux = if u == ix { 0 } else { self.m[u * n + ix] };
            if ux == UNB {
                continue;
            }
            let row = &mut self.m[u * n..(u + 1) * n];
            for v in 0..n {
                let yv = if v == iy { 0 } else { from_y[v] };
                if v != u && yv != UNB && ux + c + yv < row[v] {
                    row[v] = ux + c + yv;
                    related |= Some(u) != z && Some(v) != z;
                }
            }
        }
        if self.capped && related {
            self.cap();
        }
        self.tighten();
    }

    /// `Facts::tighten`, over every disequality: while one sits on a bound, the bound one
    /// tighter.
    fn tighten(&mut self) {
        while !self.infeasible {
            let on_ne = (self.ne.iter()).find_map(|&(t, k)| {
                if self.bound(t, Term::Zero) == k {
                    Some((t, Term::Zero, k - 1))
                } else {
                    (self.bound(Term::Zero, t) == -k).then_some((Term::Zero, t, -k - 1))
                }
            });
            let on_dne = || {
                (self.dne.iter())
                    .find_map(|&(t, u, c)| (self.bound(t, u) == c).then_some((t, u, c - 1)))
            };
            let Some((x, y, c)) = on_ne.or_else(on_dne) else {
                break;
            };
            self.add_le(x, y, c);
        }
    }

    fn parts(a: Affine) -> (Term, i128) {
        (a.term.unwrap_or(Term::Zero), a.offset)
    }

    fn assume_le(&mut self, a: Affine, b: Affine, c: i128) {
        let ((x, cx), (y, cy)) = (Dense::parts(a), Dense::parts(b));
        if self.unstable.contains(&x) || self.unstable.contains(&y) {
            return;
        }
        self.add_le(x, y, c + cy - cx);
    }

    fn assume(&mut self, atom: Atom) {
        match atom {
            Atom::Le(a, b) => self.assume_le(a, b, 0),
            Atom::Lt(a, b) => self.assume_le(a, b, -1),
            Atom::Eq(a, b) => {
                self.assume_le(a, b, 0);
                self.assume_le(b, a, 0);
            }
            Atom::Ne(a, b) => match (Dense::parts(a), Dense::parts(b)) {
                ((Term::Zero, cx), (Term::Zero, cy)) if cx == cy => self.contradict(),
                ((Term::Zero, _), (Term::Zero, _)) => {}
                ((t, cx), (Term::Zero, cy)) | ((Term::Zero, cy), (t, cx))
                    if !self.infeasible && !self.unstable.contains(&t) =>
                {
                    self.ne.insert((t, cy - cx));
                }
                ((Term::Zero, _), _) | (_, (Term::Zero, _)) => {}
                ((x, cx), (y, cy))
                    if !self.infeasible
                        && !self.unstable.contains(&x)
                        && !self.unstable.contains(&y) =>
                {
                    if x == y {
                        if cx == cy {
                            self.contradict();
                        }
                    } else if !self.dne_holds(x, y, cy - cx) {
                        self.set_dne(x, y, cy - cx);
                    }
                }
                _ => {}
            },
        }
        self.tighten();
    }

    /// `Facts::dne_holds`: recorded, or the bounds keep `t − u` off `c`.
    fn dne_holds(&self, t: Term, u: Term, c: i128) -> bool {
        self.dne.contains(&(t, u, c)) || self.bound(t, u) < c || self.bound(u, t) < -c
    }

    /// `Facts::set_dne`: both directions, then each term past `NE_CAP` drops its last.
    fn set_dne(&mut self, t: Term, u: Term, c: i128) {
        self.dne.insert((t, u, c));
        self.dne.insert((u, t, -c));
        for x in [t, u] {
            loop {
                let own: Vec<(Term, Term, i128)> =
                    self.dne.iter().filter(|e| e.0 == x).copied().collect();
                let Some(&(_, y, k)) = own.last().filter(|_| own.len() > 16) else {
                    break;
                };
                self.dne.remove(&(x, y, k));
                self.dne.remove(&(y, x, -k));
            }
        }
    }

    /// `Facts::hand_on_dne`: `x`'s disequalities go to the first other term, in term
    /// order, that both bounds with `x` pin equal to it, each kept (tighter than through
    /// `0`).
    fn hand_on_dne(&mut self, x: Term) {
        let own: Vec<(Term, i128)> = (self.dne.iter())
            .filter(|e| e.0 == x)
            .map(|e| (e.1, e.2))
            .collect();
        if own.is_empty() {
            return;
        }
        let mut others: Vec<Term> = (self.terms.iter().copied())
            .filter(|&w| w != x && w != Term::Zero)
            .collect();
        others.sort_unstable();
        let up = |t: Term| self.bound(t, Term::Zero);
        let down = |t: Term| self.bound(Term::Zero, t);
        let pinned = others.into_iter().find_map(|w| {
            let (o, i) = (self.bound(x, w), self.bound(w, x));
            let kept = o < sum(up(x), down(w)) && i < sum(up(w), down(x));
            (o != UNB && o == -i && kept).then_some((w, o))
        });
        let Some((w, d)) = pinned else {
            return;
        };
        for (u, c) in own {
            if u != w && !self.dne_holds(w, u, c - d) {
                self.set_dne(w, u, c - d);
            }
        }
    }

    fn kill(&mut self, x: Term) {
        self.hand_on_dne(x);
        self.retain(|t| t != x);
        self.ne.retain(|&(t, _)| t != x);
        self.dne.retain(|&(t, u, _)| t != x && u != x);
    }

    fn unsettle(&mut self, x: Term) {
        self.kill(x);
        self.unstable.insert(x);
    }

    /// `self` with every term of `unstable` forgotten and recorded as unstable.
    fn settled(mut self, unstable: std::collections::BTreeSet<Term>) -> Dense {
        for &t in &unstable {
            self.kill(t);
        }
        self.unstable = unstable;
        self
    }

    fn assign(&mut self, x: Term, v: Option<Affine>, (lo, hi): (i128, i128)) {
        match v {
            Some(Affine {
                term: Some(t),
                offset: c,
            }) if t == x => {
                if let Some(i) = self.index(x) {
                    let n = self.terms.len();
                    for j in (0..n).filter(|&j| j != i) {
                        for (k, d) in [(i * n + j, c), (j * n + i, -c)] {
                            if self.m[k] != UNB {
                                self.m[k] += d;
                            }
                        }
                    }
                }
                let moved: Vec<(Term, i128)> = (self.ne.iter())
                    .filter(|&&(t, _)| t == x)
                    .map(|&(t, k)| (t, k + c))
                    .collect();
                self.ne.retain(|&(t, _)| t != x);
                self.ne.extend(moved);
                // `x − u ≠ k` of the old `x` is `x − u ≠ k + c` of the new one.
                self.dne = (self.dne.iter())
                    .map(|&(t, u, k)| match (t == x, u == x) {
                        (true, _) => (t, u, k + c),
                        (_, true) => (t, u, k - c),
                        _ => (t, u, k),
                    })
                    .collect();
            }
            _ => {
                self.kill(x);
                if let Some(v) = v
                    && !self.unstable.contains(&x)
                {
                    self.assume(Atom::Eq(Affine::term(x), v));
                    self.copy_differ(x, v);
                }
            }
        }
        if !self.unstable.contains(&x) {
            self.add_le(x, Term::Zero, hi);
            self.add_le(Term::Zero, x, -lo);
        }
    }

    /// `Facts::copy_differ`.
    fn copy_differ(&mut self, x: Term, v: Affine) {
        let Some(t) = v.term.filter(|&t| t != x) else {
            return;
        };
        let ne: Vec<i128> = (self.ne.iter()).filter(|e| e.0 == t).map(|e| e.1).collect();
        let dne: Vec<(Term, i128)> = (self.dne.iter())
            .filter(|e| e.0 == t && e.1 != x)
            .flat_map(|&(_, u, d)| self.equals(u).into_iter().map(move |(w, e)| (w, d + e)))
            .filter(|&(w, _)| w != x)
            .collect();
        for k in ne {
            self.assume(Atom::Ne(Affine::term(x), Affine::constant(k + v.offset)));
        }
        for (w, d) in dne {
            let k = d + v.offset;
            let other = match w {
                Term::Zero => Affine::constant(k),
                w => Affine::term(w).plus(k),
            };
            self.assume(Atom::Ne(Affine::term(x), other));
        }
    }

    /// `factstate::equals`: `u` itself, `0` where its bounds against `0` meet, then in term
    /// order each term both kept bounds pin it to.
    fn equals(&self, u: Term) -> Vec<(Term, i128)> {
        let mut out = vec![(u, 0)];
        let up = |t: Term| self.bound(t, Term::Zero);
        let down = |t: Term| self.bound(Term::Zero, t);
        if up(u) != UNB && up(u) == -down(u) {
            out.push((Term::Zero, up(u)));
        }
        let mut others: Vec<Term> = (self.terms.iter().copied())
            .filter(|&w| w != u && w != Term::Zero)
            .collect();
        others.sort_unstable();
        for w in others {
            let (o, i) = (self.bound(u, w), self.bound(w, u));
            let kept = o < sum(up(u), down(w)) && i < sum(up(w), down(u));
            if o != UNB && o == -i && kept {
                out.push((w, o));
            }
        }
        out
    }

    fn entails_ne(&self, t: Term, k: i128) -> bool {
        let below = self.bound(t, Term::Zero);
        let above = self.bound(Term::Zero, t);
        self.infeasible
            || self.ne.contains(&(t, k))
            || below != UNB && below < k
            || above != UNB && above < -k
    }

    fn join(a: &Dense, b: &Dense) -> Dense {
        let unstable = a.unstable.union(&b.unstable).copied().collect();
        let out = match (a.infeasible, b.infeasible) {
            (_, true) => a.clone(),
            (true, false) => b.clone(),
            _ => {
                let mut out = Dense {
                    terms: a.terms.clone(),
                    capped: a.capped,
                    ..Dense::default()
                };
                for &x in &a.terms {
                    for &y in &a.terms {
                        out.m.push(a.bound(x, y).max(b.bound(x, y)));
                    }
                }
                out.retain(|_| true);
                if out.capped {
                    out.cap();
                }
                out.ne = (a.ne.iter().chain(&b.ne))
                    .filter(|&&(t, k)| a.entails_ne(t, k) && b.entails_ne(t, k))
                    .copied()
                    .collect();
                out.dne = (a.dne.iter().filter(|e| b.dne_holds(e.0, e.1, e.2)))
                    .chain(b.dne.iter().filter(|e| a.dne_holds(e.0, e.1, e.2)))
                    .copied()
                    .collect();
                out.tighten();
                out
            }
        };
        out.settled(unstable)
    }

    /// The head's bounds against `0` that `back` entails, then its bounds between two terms
    /// that `back` entails and those do not imply, but, capped, none of a term with more than
    /// `RELATED_CAP` of them either way, closed, then capped once (`Facts::widen`).
    fn widen(head: &Dense, back: &Dense) -> Dense {
        if head.infeasible {
            return if back.infeasible { head } else { back }.clone();
        }
        let unstable = head.unstable.union(&back.unstable).copied().collect();
        if back.infeasible {
            return head.clone().settled(unstable);
        }
        let mut out = Dense {
            capped: head.capped,
            ..Dense::default()
        };
        let named: Vec<Term> = (head.terms.iter().copied())
            .filter(|&t| t != Term::Zero)
            .collect();
        for &t in &named {
            for (x, y) in [(t, Term::Zero), (Term::Zero, t)] {
                let c = head.bound(x, y);
                if c != UNB && back.bound(x, y) <= c {
                    out.add_le(x, y, c);
                }
            }
        }
        let mut kept = Vec::new();
        for &x in &named {
            for &y in named.iter().filter(|&&y| y != x) {
                let c = head.bound(x, y);
                let through_zero = sum(out.bound(x, Term::Zero), out.bound(Term::Zero, y));
                if c != UNB && back.bound(x, y) <= c && c < through_zero {
                    kept.push((x, y, c));
                }
            }
        }
        kept.sort_unstable();
        let over = |t: Term| {
            let outs = kept.iter().filter(|e| e.0 == t).count();
            let ins = kept.iter().filter(|e| e.1 == t).count();
            head.capped && (outs > RELATED_CAP || ins > RELATED_CAP)
        };
        let demoted: Vec<Term> = named.iter().copied().filter(|&t| over(t)).collect();
        out.capped = false;
        for &(x, y, c) in &kept {
            if !demoted.contains(&x) && !demoted.contains(&y) {
                out.add_le(x, y, c);
            }
        }
        out.capped = head.capped;
        if out.capped {
            out.cap();
        }
        out.ne = (head.ne.iter())
            .filter(|&&(t, k)| back.entails_ne(t, k))
            .copied()
            .collect();
        out.dne = (head.dne.iter())
            .filter(|e| back.dne_holds(e.0, e.1, e.2))
            .copied()
            .collect();
        out.tighten();
        out.settled(unstable)
    }

    /// The head of a loop entered with `entry` after a back edge `back` (`Facts::widen_from`).
    fn widen_from(entry: &Dense, head: &Dense, back: &Dense) -> Dense {
        let kept = Dense::widen(head, back);
        let same = |a: &Dense, b: &Dense| a.describe() == b.describe();
        if head.infeasible || back.infeasible || same(&kept, head) || same(head, entry) {
            return kept;
        }
        Dense::widen(entry, &Dense::join(head, back))
    }

    /// As `Facts::describe` lists facts.
    fn describe(&self) -> Vec<String> {
        if self.infeasible {
            return vec!["unreachable (contradictory facts)".into()];
        }
        let mut le: Vec<(Term, Term, i128)> = Vec::new();
        for &x in &self.terms {
            for &y in &self.terms {
                let c = self.bound(x, y);
                if c != UNB {
                    le.push((x, y, c));
                }
            }
        }
        le.sort_unstable();
        let mut out: Vec<String> = le.into_iter().map(describe_le).collect();
        let named: std::collections::BTreeSet<Term> = (self.ne.iter().map(|e| e.0))
            .chain(self.dne.iter().map(|e| e.0))
            .collect();
        for t in named {
            out.extend((self.ne.iter().filter(|e| e.0 == t)).map(|(t, k)| format!("{t:?} != {k}")));
            out.extend((self.dne.iter().filter(|e| e.0 == t && e.0 < e.1)).map(
                |&(t, u, c)| match c {
                    0 => format!("{t:?} != {u:?}"),
                    c if c < 0 => format!("{t:?} != {u:?} - {}", -c),
                    c => format!("{t:?} != {u:?} + {c}"),
                },
            ));
        }
        out
    }
}

fn describe_le((x, y, c): (Term, Term, i128)) -> String {
    let term = |t: Term| match t {
        Term::Zero => "0".to_string(),
        t => format!("{t:?}"),
    };
    match (x, y) {
        (_, Term::Zero) => format!("{} <= {c}", term(x)),
        (Term::Zero, _) => format!("{} >= {}", term(y), -c),
        _ if c == 0 => format!("{} <= {}", term(x), term(y)),
        _ if c < 0 => format!("{} <= {} - {}", term(x), term(y), -c),
        _ => format!("{} <= {} + {c}", term(x), term(y)),
    }
}

#[derive(Clone, Debug)]
enum Op {
    Assume(Atom),
    Assign(Term, Option<Affine>),
    Kill(Term),
    Unsettle(Term),
    Branch(Vec<Op>, Vec<Op>),
    Loop(Vec<Op>),
}

/// Locals with and without type ranges, a field and a ghost.
const OP_TERMS: [Term; 6] = [
    Term::Local(0),
    Term::Local(1),
    Term::Local(2),
    Term::Local(3),
    Term::Field(0),
    Term::Ghost(0),
];
const OP_RANGE: (i128, i128) = (-8, 8);

fn draw_op_term(tc: &TestCase) -> Term {
    OP_TERMS[tc.draw(gs::integers::<usize>().max_value(OP_TERMS.len() - 1))]
}

fn draw_value(tc: &TestCase) -> Affine {
    if tc.draw(gs::booleans()) {
        Affine::term(draw_op_term(tc))
            .plus(tc.draw(gs::integers::<i128>().min_value(-3).max_value(3)))
    } else {
        Affine::constant(tc.draw(gs::integers::<i128>().min_value(-6).max_value(6)))
    }
}

fn draw_ops(tc: &TestCase, max_len: usize, depth: u32) -> Vec<Op> {
    let n = tc.draw(gs::integers::<usize>().min_value(1).max_value(max_len));
    (0..n)
        .map(|_| match tc.draw(gs::integers::<u8>().max_value(7)) {
            0..=2 => {
                let (a, b) = (draw_value(tc), draw_value(tc));
                Op::Assume(match tc.draw(gs::integers::<u8>().max_value(3)) {
                    0 => Atom::Le(a, b),
                    1 => Atom::Lt(a, b),
                    2 => Atom::Eq(a, b),
                    _ => Atom::Ne(a, b),
                })
            }
            3 => {
                let x = draw_op_term(tc);
                let v = match tc.draw(gs::integers::<u8>().max_value(2)) {
                    0 => None,
                    1 => Some(
                        Affine::term(x)
                            .plus(tc.draw(gs::integers::<i128>().min_value(-2).max_value(2))),
                    ),
                    _ => Some(draw_value(tc)),
                };
                Op::Assign(x, v)
            }
            4 => Op::Kill(draw_op_term(tc)),
            5 if depth > 0 => Op::Branch(draw_ops(tc, 3, depth - 1), draw_ops(tc, 3, depth - 1)),
            6 if depth > 0 => Op::Loop(draw_ops(tc, 3, depth - 1)),
            7 => Op::Unsettle(draw_op_term(tc)),
            _ => Op::Kill(draw_op_term(tc)),
        })
        .collect()
}

fn agree(f: &Facts, d: &Dense, ops: &[Op]) {
    f.assert_canonical();
    f.assert_tight();
    let name = |t: Term| format!("{t:?}");
    assert_eq!(f.describe(&name), d.describe(), "{ops:?}");
}

/// A program `run_both` runs, the type range of an assignment, and the comparison after
/// each step.
pub(super) struct Run<'a> {
    all: &'a [Op],
    range: (i128, i128),
    agree: fn(&Facts, &Dense, &[Op]),
    /// Compare after every step; else after each join and each loop, and at the end.
    every_step: bool,
}

fn run_both(ops: &[Op], mut f: Facts, mut d: Dense, run: &Run) -> (Facts, Dense) {
    for op in ops {
        match op {
            Op::Assume(a) => {
                f.assume(*a);
                d.assume(*a);
            }
            Op::Assign(x, v) => {
                f.assign(*x, *v, run.range);
                d.assign(*x, *v, run.range);
            }
            Op::Kill(x) => {
                f.kill(*x);
                d.kill(*x);
            }
            Op::Unsettle(x) => {
                f.unsettle(*x);
                d.unsettle(*x);
            }
            Op::Branch(a, b) => {
                let (fa, da) = run_both(a, f.clone(), d.clone(), run);
                let (fb, db) = run_both(b, f, d, run);
                f = Facts::join(&fa, &fb);
                d = Dense::join(&da, &db);
            }
            Op::Loop(body) => {
                // As `check_loop`: the head widens until a pass leaves it unchanged.
                let mut stable = false;
                let (mut from, mut dense_from) = (f.clone(), d.clone());
                for _ in 0..16 {
                    if from.is_infeasible() {
                        (from, dense_from) = (f.clone(), d.clone());
                    }
                    let (fb, db) = run_both(body, f.clone(), d.clone(), run);
                    let fw = Facts::widen_from(&from, &f, &fb);
                    let dw = Dense::widen_from(&dense_from, &d, &db);
                    stable = fw == f;
                    (f, d) = (fw, dw);
                    if stable {
                        break;
                    }
                }
                assert!(stable, "the head did not stabilise: {:?}", run.all);
            }
        }
        if run.every_step || matches!(op, Op::Branch(..) | Op::Loop(..)) {
            (run.agree)(&f, &d, run.all);
        }
    }
    (f, d)
}

#[hegel::test(test_cases = 1000)]
fn facts_match_the_dense_closure(tc: TestCase) {
    let ops = draw_ops(&tc, 8, 2);
    let (mut f, mut d) = (Facts::default(), Dense::default());
    for &t in &OP_TERMS[..3] {
        f.range(t, OP_RANGE.0, OP_RANGE.1);
        d.add_le(t, Term::Zero, OP_RANGE.1);
        d.add_le(Term::Zero, t, -OP_RANGE.0);
    }
    let run = Run {
        all: &ops,
        range: OP_RANGE,
        agree,
        every_step: true,
    };
    run_both(&ops, f, d, &run);
}

/// Locals `0..=spokes`: `0` the hub.
fn hub_terms(spokes: usize) -> Vec<Term> {
    (0..=spokes).map(Term::Local).collect()
}

/// Random steps over a hub and its spokes: bounds between the hub and a spoke either way,
/// between two spokes and against `0`, kills, unsettles, branches whose arms tighten many
/// terms' bounds against `0` one way (so the join keeps bounds that neither path keeps), and
/// loops that shift all or a random share of the terms one way (so the head keeps bounds it
/// held through `0`).
fn hub_ops(rng: &mut Rng, terms: &[Term], len: u64, depth: u32) -> Vec<Op> {
    let n = terms.len() as u64;
    let any = |rng: &mut Rng| terms[rng.below(n) as usize];
    let spoke = |rng: &mut Rng| terms[1 + rng.below(n - 1) as usize];
    let off = |rng: &mut Rng| rng.below(7) as i128 - 3;
    let le =
        |x: Term, y: Term, c: i128| Op::Assume(Atom::Le(Affine::term(x), Affine::term(y).plus(c)));
    // All terms but a few, or a random share.
    let many = |rng: &mut Rng| -> Vec<Term> {
        let (all, share) = (rng.below(2) == 0, rng.below(4));
        let skip = rng.below(4);
        (terms.iter().copied())
            .filter(|_| {
                if all {
                    rng.below(n) >= skip
                } else {
                    rng.below(4) <= share
                }
            })
            .collect()
    };
    let tighten = |rng: &mut Rng, ts: &[Term]| -> Vec<Op> {
        let up = rng.below(2) == 0;
        (ts.iter())
            .map(|&t| {
                let (t, k) = (
                    Affine::term(t),
                    Affine::constant(40 + rng.below(20) as i128),
                );
                Op::Assume(if up {
                    Atom::Le(t, k)
                } else {
                    Atom::Le(k.plus(-100), t)
                })
            })
            .collect()
    };
    // Many spokes bounded against the hub, one way.
    let relate = |rng: &mut Rng| -> Vec<Op> {
        let below = rng.below(2) == 0;
        (many(rng).into_iter().filter(|&s| s != terms[0]))
            .map(|s| {
                let c = off(rng);
                if below {
                    le(s, terms[0], c)
                } else {
                    le(terms[0], s, c)
                }
            })
            .collect()
    };
    (0..1 + rng.below(len))
        .map(|_| match rng.below(if depth > 0 { 16 } else { 9 }) {
            0..=2 => {
                let (s, c) = (spoke(rng), off(rng));
                match rng.below(2) {
                    0 => le(s, terms[0], c),
                    _ => le(terms[0], s, c),
                }
            }
            3 => {
                let (s, t, c) = (spoke(rng), spoke(rng), off(rng));
                le(s, t, c)
            }
            4 => {
                let (t, k) = (any(rng), rng.below(800) as i128 - 400);
                Op::Assume(match rng.below(2) {
                    0 => Atom::Le(Affine::term(t), Affine::constant(k)),
                    _ => Atom::Le(Affine::constant(k), Affine::term(t)),
                })
            }
            5 => Op::Kill(spoke(rng)),
            6 => match rng.below(10) {
                0 => Op::Unsettle(any(rng)),
                _ => Op::Kill(spoke(rng)),
            },
            7 | 8 => {
                let t = any(rng);
                Op::Assign(t, Some(Affine::term(t).plus(off(rng))))
            }
            9 | 10 => Op::Branch(
                hub_ops(rng, terms, 4, depth - 1),
                hub_ops(rng, terms, 4, depth - 1),
            ),
            11 => {
                let (a, b) = (many(rng), many(rng));
                let (mut a, mut b) = (tighten(rng, &a), tighten(rng, &b));
                a.extend(hub_ops(rng, terms, 2, 0));
                b.extend(hub_ops(rng, terms, 2, 0));
                Op::Branch(a, b)
            }
            12 => Op::Loop(relate(rng)),
            13 => {
                let a = relate(rng);
                Op::Branch(a, hub_ops(rng, terms, 2, 0))
            }
            _ => {
                let by = if rng.below(2) == 0 { 1 } else { -1 };
                let mut body: Vec<Op> = (many(rng).into_iter())
                    .map(|t| Op::Assign(t, Some(Affine::term(t).plus(by))))
                    .collect();
                body.extend(hub_ops(rng, terms, 2, 0));
                Op::Loop(body)
            }
        })
        .collect()
}

/// The bounds `Facts` entails are the capped dense matrix's, over every pair of terms.
fn agree_bounds(f: &Facts, d: &Dense, ops: &[Op]) {
    f.assert_canonical();
    assert_eq!(
        f.entails_le(Term::Zero, Term::Zero, -1),
        d.infeasible,
        "{ops:?}"
    );
    if d.infeasible {
        return;
    }
    let terms: Vec<(Term, Option<usize>)> = (std::iter::once(Term::Zero))
        .chain(hub_terms(RELATED_CAP + 8))
        .map(|t| (t, d.index(t)))
        .collect();
    for &(x, i) in &terms {
        for &(y, j) in terms.iter().filter(|e| e.0 != x) {
            let c = match (i, j) {
                (Some(i), Some(j)) => d.at(i, j),
                _ => UNB,
            };
            assert_eq!(
                f.bound(x, y),
                (c != UNB).then_some(c),
                "{x:?} − {y:?} after {ops:?}"
            );
        }
    }
}

/// Facts relating a hub to about `RELATED_CAP` spokes agree with decision 411's dense matrix
/// under decision 565's cap (`Dense::cap`): which terms pass it, counted on the closure, on
/// a join and on a widened loop head, at and around the boundary; and, with a few spokes,
/// with the uncapped matrix on loops whose terms move together. Fixed seeds, so the
/// mutation pass sees the same programs each run: 1–20, and 175, whose loop's
/// back edge keeps bounds of a term near the cap that the head holds only through `0`
/// (`kept_relations` must not count them).
#[test]
fn capped_facts_match_the_capped_dense_closure() {
    std::thread::scope(|s| {
        let cases: Vec<_> = ((1..=20).chain([175]))
            .map(|seed| (seed, s.spawn(move || capped_case(seed))))
            .collect();
        for (seed, case) in cases {
            if let Err(p) = case.join() {
                eprintln!("seed {seed}");
                std::panic::resume_unwind(p);
            }
        }
    });
}

/// `x ≤ y` with `y ≤ v + 25` kept: closing reads `v`'s new bound against `0` for `x − v`,
/// not `y`'s, so `x − v ≤ 25` is kept (decision 565's `closing`).
#[test]
fn closing_reads_each_targets_own_new_bound() {
    let (x, y, v) = (Term::Local(1), Term::Local(2), Term::Local(3));
    let le = |a: Term, b: Affine| Op::Assume(Atom::Le(Affine::term(a), b));
    let ge = |a: Term, k: i128| Op::Assume(Atom::Le(Affine::constant(k), Affine::term(a)));
    let ops = vec![
        le(x, Affine::constant(10)),
        ge(x, -10),
        le(y, Affine::constant(100)),
        ge(y, -100),
        ge(v, -50),
        le(y, Affine::term(v).plus(25)),
        le(x, Affine::term(y)),
    ];
    let (f, d) = run_both(
        &ops,
        Facts::default(),
        Dense::default(),
        &Run {
            all: &ops,
            range: OP_RANGE,
            agree,
            every_step: true,
        },
    );
    assert_eq!((f.bound(x, v), d.bound(x, v)), (Some(25), 25));
}

fn capped_case(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let spokes = match rng.below(4) {
        0 => 2 + rng.below(6) as usize,
        _ => RELATED_CAP - 2 + rng.below(6) as usize,
    };
    let terms = hub_terms(spokes);
    let (hub, mut ops) = (terms[0], Vec::new());
    for &t in &terms {
        let (hi, lo) = (100 + rng.below(400) as i128, 100 + rng.below(400) as i128);
        ops.push(Op::Assume(Atom::Le(Affine::term(t), Affine::constant(hi))));
        ops.push(Op::Assume(Atom::Le(Affine::constant(-lo), Affine::term(t))));
    }
    // Out of 10, how many spokes lie below the hub, and how many are equal to it.
    let (below, equal) = [(10, 0), (0, 0), (9, 0), (1, 0), (5, 1)][rng.below(5) as usize];
    for &s in &terms[1..] {
        let c = rng.below(7) as i128 - 3;
        let (s, h) = (Affine::term(s), Affine::term(hub));
        let r = rng.below(10);
        ops.push(Op::Assume(if r < equal {
            Atom::Eq(s, h.plus(c))
        } else if r < below {
            Atom::Le(s, h.plus(c))
        } else {
            Atom::Le(h, s.plus(c))
        }));
    }
    ops.extend(hub_ops(&mut rng, &terms, 10, 2));
    let d = Dense {
        capped: true,
        ..Dense::default()
    };
    let run = Run {
        all: &ops,
        range: (-1000, 1000),
        agree: agree_bounds,
        every_step: false,
    };
    let (f, d) = run_both(&ops, Facts::default(), d, &run);
    agree_bounds(&f, &d, &ops);
}

/// `ops` on `f` alone, each branch's two paths joined both ways, and each loop head widened,
/// over the terms they do not share and over every term, which must agree
/// (`Facts::apart_only`).
fn run_joins(ops: &[Op], mut f: Facts, range: (i128, i128), all: &[Op]) -> Facts {
    for op in ops {
        match op {
            Op::Assume(a) => f.assume(*a),
            Op::Assign(x, v) => f.assign(*x, *v, range),
            Op::Kill(x) => f.kill(*x),
            Op::Unsettle(x) => f.unsettle(*x),
            Op::Branch(a, b) => {
                let fa = run_joins(a, f.clone(), range, all);
                let fb = run_joins(b, f, range, all);
                for (x, y) in [(&fa, &fb), (&fb, &fa)] {
                    if let Some((apart, full)) = Facts::joins(x, y) {
                        assert_eq!(apart, full, "{all:?}");
                    }
                }
                f = Facts::join(&fa, &fb);
            }
            Op::Loop(body) => {
                let mut from = f.clone();
                for _ in 0..8 {
                    if from.is_infeasible() {
                        from = f.clone();
                    }
                    let back = run_joins(body, f.clone(), range, all);
                    if let Some((apart, full)) = Facts::widens(&f, &back) {
                        assert_eq!(apart, full, "{all:?}");
                    }
                    let head = Facts::widen_from(&from, &f, &back);
                    let stable = head == f;
                    f = head;
                    if stable {
                        break;
                    }
                }
            }
        }
    }
    f
}

/// Joining two paths, or widening a loop head, over the terms they do not share is doing it
/// over every term, on drawn programs and on hub programs past the caps (fixed seeds 1–40).
#[hegel::test(test_cases = 1000)]
fn apart_join_is_the_full_join(tc: TestCase) {
    let ops = draw_ops(&tc, 8, 3);
    let mut f = Facts::default();
    for &t in &OP_TERMS[..3] {
        f.range(t, OP_RANGE.0, OP_RANGE.1);
    }
    run_joins(&ops, f, OP_RANGE, &ops);
}

/// `apart_join_is_the_full_join` on hub programs past the caps, one per seed of `seeds`.
fn apart_join_past_the_caps(seeds: std::ops::RangeInclusive<u64>) {
    for seed in seeds {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let terms = hub_terms(RELATED_CAP - 2 + rng.below(6) as usize);
        let mut ops: Vec<Op> = (terms.iter())
            .flat_map(|&t| {
                let (hi, lo) = (100 + rng.below(400) as i128, 100 + rng.below(400) as i128);
                [
                    Op::Assume(Atom::Le(Affine::term(t), Affine::constant(hi))),
                    Op::Assume(Atom::Le(Affine::constant(-lo), Affine::term(t))),
                ]
            })
            .collect();
        ops.extend(hub_ops(&mut rng, &terms, 10, 2));
        run_joins(&ops, Facts::default(), (-1000, 1000), &ops);
    }
}

// Seeds 1–40 in slices of five, so the tests share the work.
#[test]
fn apart_join_is_the_full_join_past_the_caps_1_5() {
    apart_join_past_the_caps(1..=5);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_6_10() {
    apart_join_past_the_caps(6..=10);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_11_15() {
    apart_join_past_the_caps(11..=15);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_16_20() {
    apart_join_past_the_caps(16..=20);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_21_25() {
    apart_join_past_the_caps(21..=25);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_26_30() {
    apart_join_past_the_caps(26..=30);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_31_35() {
    apart_join_past_the_caps(31..=35);
}

#[test]
fn apart_join_is_the_full_join_past_the_caps_36_40() {
    apart_join_past_the_caps(36..=40);
}

/// Two paths that differ only in `x`'s bound against `0`: a term a kept bound relates to `x`
/// is apart too, since the join may tighten or drop that bound, and a term related to
/// neither is not.
#[test]
fn apart_reaches_the_terms_a_kept_bound_relates() {
    let (x, y, z) = (Term::Local(1), Term::Local(2), Term::Local(3));
    let mut f = Facts::default();
    for t in [x, y, z] {
        f.range(t, -100, 100);
    }
    f.assume(Atom::Le(Affine::term(x), Affine::term(y).plus(1)));
    let (mut a, b) = (f.clone(), f);
    a.assume(Atom::Le(Affine::term(x), Affine::constant(5)));
    assert_eq!(Facts::apart_terms(&a, &b), vec![x, y]);
    let (apart, full) = Facts::joins(&a, &b).expect("feasible");
    assert_eq!(apart, full);
}

/// A loop in a loop whose head loses the bounds that gave a weaker one: `x`, which a branch of
/// the inner loop sets, holds bounds through `p` that go, and what they left weakened by the
/// type's range at every pass for good before a head was drawn from its loop's entry alone
/// (`A-fact-nested-loop-head`, whose function this is).
#[test]
fn a_loop_head_drawn_from_its_entry_reaches_its_fixpoint() {
    let [p, y, x] = [0, 1, 2].map(Term::Local);
    let range = (i128::from(i64::MIN), i128::from(i64::MAX));
    let eq = |t: Term, k: i128| Op::Assume(Atom::Eq(Affine::term(t), Affine::constant(k)));
    let ne = |t: Term, k: i128| Op::Assume(Atom::Ne(Affine::term(t), Affine::constant(k)));
    let set = |t: Term, k: i128| Op::Assign(t, Some(Affine::constant(k)));
    let (yt, pt) = (Affine::term(y), Affine::term(p));
    let inner = Op::Loop(vec![Op::Branch(
        vec![Op::Assume(Atom::Lt(yt, pt)), set(x, 1)],
        vec![Op::Assume(Atom::Le(pt, yt))],
    )]);
    let ops = [Op::Loop(vec![
        Op::Branch(vec![eq(p, 5), inner], vec![ne(p, 5)]),
        Op::Branch(vec![eq(p, 47), set(y, 6)], vec![ne(p, 47), set(y, 0)]),
    ])];
    let (mut f, mut d) = (Facts::default(), Dense::default());
    for t in [p, y] {
        f.range(t, range.0, range.1);
        d.add_le(t, Term::Zero, range.1);
        d.add_le(Term::Zero, t, -range.0);
    }
    f.assign(x, Some(pt), range);
    d.assign(x, Some(pt), range);
    let run = Run {
        all: &ops,
        range,
        agree,
        every_step: true,
    };
    run_both(&ops, f, d, &run);
}

/// A loop head keeps `x − y ≠ 10` but drops its kept `x − y ≤ 2`, which the back edge does not
/// entail: the bound through `0` left, `x − y ≤ 10`, is the one the disequality sits on, so the
/// widened head holds `x − y ≤ 9`, as the back edge does.
#[test]
fn widening_tightens_a_bound_left_on_a_disequality() {
    let (x, y) = (Term::Local(0), Term::Local(1));
    let start = || {
        let mut f = Facts::default();
        for t in [x, y] {
            f.range(t, 0, 10);
        }
        f.assume(Atom::Ne(Affine::term(x), Affine::term(y).plus(10)));
        f
    };
    let (mut head, back) = (start(), start());
    head.assume(Atom::Le(Affine::term(x), Affine::term(y).plus(2)));
    let w = Facts::widen(&head, &back);
    w.assert_tight();
    assert!(w.entails_le(x, y, 9), "{w:?}");
    assert!(!w.entails_le(x, y, 8), "{w:?}");
}

/// `x − y ≠ 10` recorded first, then `x ≤ 10` and `y ≥ 0`, bounds against `0` alone: the
/// bound through `0`, `x − y ≤ 10`, is the one the disequality sits on, so the facts hold
/// `x − y ≤ 9` in either order the two bounds arrive.
#[test]
fn a_bound_through_zero_on_a_disequality_tightens() {
    let (x, y) = (Term::Local(0), Term::Local(1));
    let ne = Atom::Ne(Affine::term(x), Affine::term(y).plus(10));
    let up = Atom::Le(Affine::term(x), Affine::constant(10));
    let down = Atom::Le(Affine::constant(0), Affine::term(y));
    for order in [[ne, up, down], [ne, down, up]] {
        let mut f = Facts::default();
        for a in order {
            f.assume(a);
        }
        f.assert_tight();
        assert!(f.entails_le(x, y, 9), "{order:?}: {f:?}");
    }
}

/// `x := t + 2` where `t − u ≠ 0` and `u = w + 3`: `x` records `x − w ≠ 5`, so a join with a
/// path that knows only that keeps it, though the other path names neither `t` nor `u`.
#[test]
fn a_binding_copies_a_disequality_through_a_pinned_term() {
    let (x, t, u, w) = (
        Term::Local(0),
        Term::Local(1),
        Term::Local(2),
        Term::Local(3),
    );
    let fresh = || {
        let mut f = Facts::default();
        for v in [x, t, u, w] {
            f.range(v, -100, 100);
        }
        f
    };
    let goal = Atom::Ne(Affine::term(x), Affine::term(w).plus(5));
    let mut a = fresh();
    a.assume(Atom::Eq(Affine::term(u), Affine::term(w).plus(3)));
    a.assume(Atom::Ne(Affine::term(t), Affine::term(u)));
    a.assign(x, Some(Affine::term(t).plus(2)), (-100, 100));
    let mut b = fresh();
    b.assume(goal);
    assert!(Facts::join(&a, &b).entails_atom(goal), "{a:?}");
}

/// Over the integers `i ≤ n` and `i ≠ n` give `i < n`, then `i < m` through `n ≤ m`, and a
/// constant bound a disequality sits on tightens likewise: in every order the atoms arrive,
/// and on a path joined with one that knows `i < n` itself.
#[test]
fn a_disequality_on_a_bound_tightens_it_in_any_order() {
    let (i, n, m) = (Affine::local(0), Affine::local(1), Affine::local(2));
    let atoms = [
        Atom::Le(i, n),
        Atom::Ne(n, i),
        Atom::Le(n, m.plus(2)),
        Atom::Le(i, Affine::constant(5)),
        Atom::Ne(i, Affine::constant(5)),
        Atom::Ne(Affine::constant(4), i),
    ];
    let orders = [
        [0, 1, 2, 3, 4, 5],
        [5, 4, 3, 2, 1, 0],
        [1, 2, 0, 4, 5, 3],
        [2, 1, 4, 0, 3, 5],
        [4, 5, 1, 3, 2, 0],
    ];
    let mut seen: Option<Facts> = None;
    for order in orders {
        let mut f = Facts::default();
        for t in 0..3 {
            f.range(Term::Local(t), -100, 100);
        }
        for k in order {
            f.assume(atoms[k]);
        }
        f.assert_canonical();
        f.assert_tight();
        assert!(f.entails_atom(Atom::Lt(i, n)), "{order:?}: {f:?}");
        assert!(f.entails_atom(Atom::Lt(i, m.plus(2))), "{order:?}: {f:?}");
        assert!(
            f.entails_atom(Atom::Le(i, Affine::constant(3))),
            "{order:?}: {f:?}"
        );
        assert!(!f.entails_atom(Atom::Lt(i, m.plus(1))), "{order:?}: {f:?}");
        if let Some(s) = &seen {
            assert_eq!(s, &f, "{order:?}");
        }
        seen = Some(f);
    }
    let f = seen.expect("an order ran");
    let mut other = Facts::default();
    for t in 0..3 {
        other.range(Term::Local(t), -100, 100);
    }
    other.assume(Atom::Lt(i, n));
    assert!(Facts::join(&f, &other).entails_atom(Atom::Lt(i, n)));
}

/// A tiny deterministic generator, for programs too large to draw step by step.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Facts that relate far more terms than the caps allow stay true of a run that satisfies
/// everything assumed: a capped term forgets, it never invents. A case is one drawn seed and
/// the work on 160 terms it starts, which the health check times as the drawing of an input.
#[hegel::test(test_cases = 40, suppress_health_check = [HealthCheck::TooSlow])]
fn capped_facts_stay_true(tc: TestCase) {
    const N: usize = 160;
    let mut rng = Rng(tc.draw(gs::integers::<u64>().min_value(1)));
    let val: Vec<i128> = (0..N).map(|_| rng.below(41) as i128 - 20).collect();
    let term = |i: usize| Term::Local(i);
    // An atom true of `val`: a difference bound with some slack, an equality, or a
    // disequality with a constant.
    let true_atom = |rng: &mut Rng, val: &[i128]| {
        let (i, j) = (rng.below(N as u64) as usize, rng.below(N as u64) as usize);
        let (x, y) = (Affine::term(term(i)), Affine::term(term(j)));
        match rng.below(4) {
            0 => Atom::Eq(x, y.plus(val[i] - val[j])),
            1 => {
                // On a few terms, so their disequalities pass `NE_CAP`.
                let t = i % 4;
                let k = val[t] + 1 + rng.below(40) as i128;
                Atom::Ne(Affine::term(term(t)), Affine::constant(k))
            }
            _ => Atom::Le(x, y.plus(val[i] - val[j] + rng.below(3) as i128)),
        }
    };
    let check = |f: &Facts, val: &[i128]| {
        f.assert_canonical();
        assert!(
            !f.entails_le(Term::Zero, Term::Zero, -1),
            "contradiction from true facts"
        );
        for i in 0..N {
            for j in 0..N {
                if let Some(c) = f.bound(term(i), term(j)) {
                    assert!(val[i] - val[j] <= c, "x{i} − x{j} ≤ {c} is false");
                }
            }
            for k in -60..60 {
                assert!(!f.entails_ne(Affine::term(term(i)), k) || val[i] != k);
            }
        }
    };
    let mut f = Facts::default();
    for i in 0..N {
        f.range(term(i), -1000, 1000);
    }
    for _ in 0..6 {
        for _ in 0..300 {
            f.assume(true_atom(&mut rng, &val));
        }
        check(&f, &val);
        // Two paths that each learn more of the same run.
        let (mut a, mut b) = (f.clone(), f.clone());
        for _ in 0..200 {
            a.assume(true_atom(&mut rng, &val));
            b.assume(true_atom(&mut rng, &val));
        }
        f = Facts::join(&a, &b);
        check(&f, &val);
        // A loop pass that moves some terms: the head keeps only what both runs satisfy.
        let mut back = f.clone();
        let mut moved = val.clone();
        for _ in 0..40 {
            let (i, j) = (rng.below(N as u64) as usize, rng.below(N as u64) as usize);
            back.assign(term(i), Some(Affine::term(term(j)).plus(1)), (-1000, 1000));
            moved[i] = moved[j] + 1;
        }
        let head = Facts::widen(&f, &back);
        check(&head, &val);
        check(&head, &moved);
        // The head holds of `val`, so the next round keeps assuming atoms true of it.
        f = head;
    }
}
