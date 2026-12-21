//! Coverage of a `match` (surface.md §5 "Patterns"): which arms some value reaches and a value
//! no arm matches, by Maranget's usefulness ("Warnings for pattern matching", JFP 2007)
//! **[from OCaml, Rust]**, independent of how the `match` is compiled.
//!
//! `explore` splits the value space at the leftmost position some row tests, its constructors in
//! declaration order (`true` before `false`, integer segments in order of the first row holding
//! each, string literals in order of the first row naming each, then the strings none names),
//! marking the arm each part reaches first and keeping the first value no arm matches. A
//! sub-matrix met again, by its cells (positions no row tests left out), covers what it did and
//! is not searched again, so the cost follows the distinct sub-matrices, not the paths to them;
//! an arm only such a sub-matrix reaches is then judged alone, useful (`is_useful`) against the
//! unguarded arms before it. Exhaustiveness is NP-complete (each `Bool` position a variable), so
//! the search is bounded (`MAX_COVERAGE`): a `match` past it is `S-Match`, too large.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::{
    CHAR_DOM, Enums, FirstRow, Interval, Occ, Pat, SliceCell, SliceLen, alternatives, byte_pat,
    slice_cell, split_lengths, str_written,
};
use crate::surface::lower::env::Env;
use crate::syntax::{Span, encode_char};

#[cfg(test)]
mod tests;

/// The sub-matrix cells the search may visit (each step charges its matrix): far above any
/// `match` a program writes, and the bound on one whose coverage is a hard search (S-Match).
pub(in crate::surface::lower) const MAX_COVERAGE: usize = 1 << 24;

/// What `coverage` found.
pub(in crate::surface::lower) struct Coverage {
    /// Per arm, whether some value reaches it.
    pub reached: Vec<bool>,
    /// A value no arm matches, written as a pattern (`Err(NoDigits(_))`).
    pub missing: Option<String>,
    /// The search passed `MAX_COVERAGE`: neither of the above is known.
    pub too_large: bool,
}

/// The coverage of the arms `pats`, tried in order, an arm `guarded` covering nothing.
pub(in crate::surface::lower) fn coverage(
    env: &Env,
    enums: &Enums,
    pats: &[Pat],
    guarded: &[bool],
) -> Coverage {
    let mut interned = HashSet::new();
    let rows: Vec<Row> = (pats.iter().enumerate())
        .map(|(arm, p)| Row {
            pats: vec![erase(p, &mut interned)],
            arm,
        })
        .collect();
    let mut s = Search {
        enums,
        guarded,
        wild: erase(&Pat::Any(None), &mut interned),
        interned,
        steps: 0,
        reached: vec![false; pats.len()],
        seen: HashSet::new(),
        pruned: false,
        useful: HashMap::new(),
        path: HashMap::new(),
        witness: None,
    };
    s.explore(&[Vec::new()], rows.clone());
    // A sub-matrix met again was not searched again, so an arm only it reaches is judged
    // alone: useful against the unguarded arms before it.
    for (i, r) in rows.iter().enumerate() {
        if s.reached[i] || !s.pruned || s.steps > MAX_COVERAGE {
            continue;
        }
        let before: Vec<Vec<Rc<Pat>>> = (rows[..i].iter())
            .filter(|p| !guarded[p.arm])
            .map(|p| p.pats.clone())
            .collect();
        s.reached[i] = s.is_useful(before, r.pats.clone());
    }
    let too_large = s.steps > MAX_COVERAGE;
    let missing = (s.witness.as_ref()).map(|path| show(env, &mut Vec::new(), path));
    Coverage {
        reached: s.reached,
        missing,
        too_large,
    }
}

/// `p` without binders and spans: what coverage reads of it, each node the one `interned`
/// holds equal to it, so equal patterns are one (`push_ids`).
fn erase(p: &Pat, interned: &mut HashSet<Rc<Pat>>) -> Rc<Pat> {
    let mut all = |ps: &[Rc<Pat>]| ps.iter().map(|q| erase(q, interned)).collect();
    let pat = match p {
        Pat::Any(_) => Pat::Any(None),
        Pat::At(_, q) => return erase(q, interned),
        Pat::Ctor {
            en, variant, args, ..
        } => Pat::Ctor {
            en: en.clone(),
            variant: variant.clone(),
            span: Span::default(),
            args: all(args),
        },
        Pat::Struct {
            st,
            written,
            fields,
            args,
            ..
        } => Pat::Struct {
            st: st.clone(),
            written: written.clone(),
            span: Span::default(),
            fields: fields.clone(),
            args: all(args),
        },
        Pat::Array { args, .. } => Pat::Array {
            span: Span::default(),
            args: all(args),
        },
        Pat::Slice {
            prefix,
            rest,
            suffix,
            ..
        } => Pat::Slice {
            span: Span::default(),
            prefix: all(prefix),
            rest: rest.as_ref().map(|_| None),
            suffix: all(suffix),
            parts: Vec::new(),
        },
        Pat::Int { lo, hi, dom, .. } => Pat::Int {
            lo: *lo,
            hi: *hi,
            suf: None,
            dom: *dom,
            span: Span::default(),
        },
        Pat::Char { lo, hi, .. } => Pat::Char {
            lo: *lo,
            hi: *hi,
            span: Span::default(),
        },
        Pat::Bool(b, _) => Pat::Bool(*b, Span::default()),
        Pat::Str { value, bytes, .. } => Pat::Str {
            value: value.clone(),
            bytes: *bytes,
            span: Span::default(),
        },
        Pat::Or(ps) => Pat::Or(all(ps)),
    };
    intern(pat, interned)
}

/// The one pattern `interned` holds equal to `pat`, added if there is none.
fn intern(pat: Pat, interned: &mut HashSet<Rc<Pat>>) -> Rc<Pat> {
    if let Some(one) = interned.get(&pat) {
        return one.clone();
    }
    let one = Rc::new(pat);
    interned.insert(one.clone());
    one
}

/// An erased cell of a slice position as a slice pattern (`slice_cell`), each byte of a
/// byte-string literal interned; `None` for `_` and a pattern of another kind.
fn cell(p: &Pat, interned: &mut HashSet<Rc<Pat>>) -> Option<SliceCell> {
    slice_cell(p, &mut |b, _| {
        intern(byte_pat(b, Span::default()), interned)
    })
}

/// Whether `p` is a slice pattern: its position is a slice's, whose byte-string literals are
/// slices of their bytes.
fn is_slice(p: &Pat) -> bool {
    matches!(p, Pat::Slice { .. })
}

/// Appends the cells `cells` to `key`, by identity: equal patterns are one `Rc` (`erase`).
fn push_ids(key: &mut Vec<usize>, cells: &[Rc<Pat>]) {
    key.extend(cells.iter().map(|c| Rc::as_ptr(c) as usize));
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Row {
    pats: Vec<Rc<Pat>>,
    arm: usize,
}

impl Row {
    fn all_any(&self) -> bool {
        self.pats.iter().all(|p| p.is_any())
    }

    /// `self` with column `c` replaced by `with`.
    fn replace(&self, c: usize, with: &[Rc<Pat>]) -> Row {
        let mut pats = Vec::with_capacity(self.pats.len() + with.len());
        pats.extend_from_slice(&self.pats[..c]);
        pats.extend_from_slice(with);
        pats.extend_from_slice(&self.pats[c + 1..]);
        Row {
            pats,
            arm: self.arm,
        }
    }
}

/// One step of a missing value: what was chosen at an occurrence.
enum Step {
    Variant(String, usize),
    Bool(bool),
    Int(String),
    Char(char),
    Struct(String, Vec<String>),
    Array(usize),
    /// A slice of a class of lengths, its elements under the steps the class names.
    Slice(SliceLen),
    /// A string literal, as a program writes it.
    Str(String),
}

struct Search<'a> {
    enums: &'a Enums,
    guarded: &'a [bool],
    /// `_`, as `erase` made it.
    wild: Rc<Pat>,
    /// The patterns `erase` made, and the bytes of byte-string literals read at a slice
    /// position (`cell`): equal ones are one.
    interned: HashSet<Rc<Pat>>,
    steps: usize,
    reached: Vec<bool>,
    /// The sub-matrices searched already, by their cells (`push_ids`) and which rows a guard may
    /// refuse: one met again covers what it did, so it is not searched again (`pruned`).
    seen: HashSet<Vec<usize>>,
    /// Whether a sub-matrix was met again: an arm only it reaches is then not marked.
    pruned: bool,
    /// `is_useful`'s answers, by the width, then `q`'s cells and `p`'s (`push_ids`).
    useful: HashMap<Vec<usize>, bool>,
    /// The choices on the way to the current sub-matrix.
    path: HashMap<Occ, Step>,
    /// The first value found that no arm matches, as `path` was there.
    witness: Option<HashMap<Occ, Step>>,
}

impl Search<'_> {
    /// Marks the arms some value of the current subspace reaches first, and records the first
    /// value it holds that no arm matches.
    fn explore(&mut self, occs: &[Occ], rows: Vec<Row>) {
        let rows = self.reachable(rows);
        let Some(r0) = rows.first() else {
            if self.witness.is_none() {
                self.witness = Some(self.path_clone());
            }
            return;
        };
        if r0.all_any() {
            self.reached[r0.arm] = true;
            if self.guarded[r0.arm] {
                let rest = rows[1..].to_vec();
                self.explore(occs, rest);
            }
            return;
        }
        // A position no row tests is `_` in any value: it is left out, so sub-matrices that
        // differ only there are one.
        let live: Vec<usize> = (0..occs.len())
            .filter(|&c| rows.iter().any(|r| !r.pats[c].is_any()))
            .collect();
        let (occs, rows): (Vec<Occ>, Vec<Row>) = match live.len() < occs.len() {
            false => (occs.to_vec(), rows),
            true => (
                live.iter().map(|&c| occs[c].clone()).collect(),
                (rows.into_iter())
                    .map(|r| Row {
                        pats: live.iter().map(|&c| r.pats[c].clone()).collect(),
                        arm: r.arm,
                    })
                    .collect(),
            ),
        };
        self.steps += rows.len() * occs.len();
        if self.steps > MAX_COVERAGE {
            return;
        }
        let mut key = Vec::with_capacity(rows.len() * (occs.len() + 1));
        for r in &rows {
            key.push(usize::from(self.guarded[r.arm]));
            push_ids(&mut key, &r.pats);
        }
        if self.seen.contains(&key) {
            self.pruned = true;
            return;
        }
        self.split(&occs, &rows);
        self.seen.insert(key);
    }

    /// `rows` without those no value reaches first: past a row that takes everything, and a row
    /// with the cells of an earlier unguarded one.
    fn reachable(&self, mut rows: Vec<Row>) -> Vec<Row> {
        if let Some(i) = (rows.iter()).position(|r| r.all_any() && !self.guarded[r.arm]) {
            rows.truncate(i + 1);
        }
        if rows.len() > 1 {
            let mut taken: HashSet<Vec<usize>> = HashSet::new();
            let keep: Vec<bool> = (rows.iter())
                .map(|r| {
                    let mut cells = Vec::with_capacity(r.pats.len());
                    push_ids(&mut cells, &r.pats);
                    let fresh = !taken.contains(&cells);
                    if !self.guarded[r.arm] {
                        taken.insert(cells);
                    }
                    fresh
                })
                .collect();
            if keep.contains(&false) {
                let mut keep = keep.into_iter();
                rows.retain(|_| keep.next().unwrap_or(true));
            }
        }
        rows
    }

    /// Whether some value matches `q` and no row of `p` (Maranget's `U(p, q)`), rows and `q`
    /// of one width. A position `q` tests takes `q`'s constructor; one only `p` tests takes each
    /// constructor of its type when `p` names them all (a `Bool`'s branch keeping fewer rows
    /// first, where a value is likelier), else the values `p` names none of.
    fn is_useful(&mut self, p: Vec<Vec<Rc<Pat>>>, q: Vec<Rc<Pat>>) -> bool {
        if p.is_empty() {
            return true;
        }
        if p.iter().any(|r| r.iter().all(|c| c.is_any())) {
            return false;
        }
        // A position neither `q` nor `p` tests is left out, as `explore` leaves it.
        let live: Vec<usize> = (0..q.len())
            .filter(|&c| !q[c].is_any() || p.iter().any(|r| !r[c].is_any()))
            .collect();
        let pick = |r: &[Rc<Pat>]| live.iter().map(|&c| r[c].clone()).collect::<Vec<_>>();
        let (p, q) = match live.len() < q.len() {
            true => (p.iter().map(|r| pick(r)).collect(), pick(&q)),
            false => (p, q),
        };
        self.steps += (p.len() + 1) * q.len();
        if self.steps > MAX_COVERAGE {
            return false;
        }
        let mut key = Vec::with_capacity((p.len() + 1) * q.len() + 1);
        key.push(q.len());
        push_ids(&mut key, &q);
        for r in &p {
            push_ids(&mut key, r);
        }
        if let Some(&u) = self.useful.get(&key) {
            return u;
        }
        let u = self.useful_split(&p, &q);
        self.useful.insert(key, u);
        u
    }

    fn useful_split(&mut self, p: &[Vec<Rc<Pat>>], q: &[Rc<Pat>]) -> bool {
        let tested = |c: usize| p.iter().any(|r| !r[c].is_any());
        let c = (q.iter().position(|x| !x.is_any()))
            .or_else(|| (0..q.len()).find(|&c| tested(c)))
            .expect("a row of `p` not all `_`");
        let with = |row: &[Rc<Pat>], cells: &[Rc<Pat>]| -> Vec<Rc<Pat>> {
            let mut r = Vec::with_capacity(row.len() + cells.len());
            r.extend_from_slice(&row[..c]);
            r.extend_from_slice(cells);
            r.extend_from_slice(&row[c + 1..]);
            r
        };
        if let Pat::Or(_) = &*q[c] {
            let mut alts = Vec::new();
            alternatives(&q[c], &mut alts);
            return (alts.iter())
                .any(|a| self.is_useful(p.to_vec(), with(q, std::slice::from_ref(a))));
        }
        if p.iter().any(|r| matches!(*r[c], Pat::Or(_))) {
            let mut rows = Vec::new();
            for r in p {
                let mut alts = Vec::new();
                alternatives(&r[c], &mut alts);
                rows.extend(alts.iter().map(|a| with(r, std::slice::from_ref(a))));
            }
            return self.is_useful(rows, q.to_vec());
        }
        if is_slice(&q[c]) || p.iter().any(|r| is_slice(&r[c])) {
            return self.useful_slice(p, q, c);
        }
        let wild = self.wild.clone();
        // `p`'s rows a constructor keeps, its fields (`fill` for a `_`) in place of column `c`.
        let spec = |keep: &dyn Fn(&Pat) -> Option<Vec<Rc<Pat>>>, fill: &[Rc<Pat>]| {
            (p.iter())
                .filter_map(|r| match &*r[c] {
                    Pat::Any(_) => Some(with(r, fill)),
                    x => keep(x).map(|cells| with(r, &cells)),
                })
                .collect::<Vec<_>>()
        };
        let first = match q[c].is_any() {
            true => (p.iter().map(|r| &r[c]))
                .find(|x| !x.is_any())
                .expect("a tested position")
                .clone(),
            false => q[c].clone(),
        };
        match &*first {
            Pat::Struct { st, fields, .. } => {
                let fill = vec![wild; fields.len()];
                let keep = |x: &Pat| match x {
                    Pat::Struct { st: s, args, .. } if s == st => Some(args.clone()),
                    _ => None,
                };
                let qc = keep(&q[c]).unwrap_or_else(|| fill.clone());
                self.is_useful(spec(&keep, &fill), with(q, &qc))
            }
            Pat::Array { args, .. } => {
                let len = args.len();
                let fill = vec![wild; len];
                let keep = |x: &Pat| match x {
                    Pat::Array { args, .. } if args.len() == len => Some(args.clone()),
                    _ => None,
                };
                let qc = keep(&q[c]).unwrap_or_else(|| fill.clone());
                self.is_useful(spec(&keep, &fill), with(q, &qc))
            }
            Pat::Ctor { en, .. } => {
                let variants = &self.enums[en];
                let of = |v: &str, arity: usize| {
                    let fill = vec![wild.clone(); arity];
                    let keep = |x: &Pat| match x {
                        Pat::Ctor {
                            en: e,
                            variant,
                            args,
                            ..
                        } if e == en && variant == v => Some(args.clone()),
                        _ => None,
                    };
                    let qc = keep(&q[c]).unwrap_or_else(|| fill.clone());
                    (spec(&keep, &fill), with(q, &qc))
                };
                if let Pat::Ctor { variant, args, .. } = &*q[c] {
                    let (rows, q) = of(variant, args.len());
                    return self.is_useful(rows, q);
                }
                let named: HashSet<&str> = (p.iter())
                    .filter_map(|r| match &*r[c] {
                        Pat::Ctor { en: e, variant, .. } if e == en => Some(variant.as_str()),
                        _ => None,
                    })
                    .collect();
                if named.len() < variants.len() {
                    return self.useful_default(p, q, c);
                }
                let branches: Vec<_> = (variants.iter()).map(|(v, arity)| of(v, *arity)).collect();
                (branches.into_iter()).any(|(rows, q)| self.is_useful(rows, q))
            }
            Pat::Bool(..) => {
                let of = |b: bool| {
                    let keep = |x: &Pat| matches!(x, Pat::Bool(y, _) if *y == b).then(Vec::new);
                    spec(&keep, &[])
                };
                if let Pat::Bool(b, _) = &*q[c] {
                    return self.is_useful(of(*b), with(q, &[]));
                }
                let named = |b: bool| p.iter().any(|r| matches!(*r[c], Pat::Bool(y, _) if y == b));
                if !(named(true) && named(false)) {
                    return self.useful_default(p, q, c);
                }
                let (mut t, mut f) = (of(true), of(false));
                if f.len() < t.len() {
                    std::mem::swap(&mut t, &mut f);
                }
                self.is_useful(t, with(q, &[])) || self.is_useful(f, with(q, &[]))
            }
            Pat::Int { .. } | Pat::Char { .. } => self.useful_int(p, q, c),
            Pat::Str { .. } => self.useful_str(p, q, c),
            Pat::Slice { .. } => unreachable!("a slice position is `useful_slice`'s"),
            Pat::Any(_) | Pat::Or(_) | Pat::At(..) => unreachable!("a tested position"),
        }
    }

    /// `U(p, q)` at a position no constructor of which `q` holds and `p` misses some: the rows
    /// of `p` with `_` there, where `q` holds `_` too, so `is_useful` leaves the position out.
    fn useful_default(&mut self, p: &[Vec<Rc<Pat>>], q: &[Rc<Pat>], c: usize) -> bool {
        let rows = p.iter().filter(|r| r[c].is_any()).cloned().collect();
        self.is_useful(rows, q.to_vec())
    }

    /// `U(p, q)` at a slice position (a byte-string literal there the slice of its bytes): the
    /// lengths cut into classes by `p`'s cells and `q`'s (`split_lengths`), each class `q` holds
    /// with the rows of `p` holding it, the position replaced by the class's elements; then,
    /// where `q` holds `_`, the lengths no class holds, with the rows of `_` (`useful_default`).
    fn useful_slice(&mut self, p: &[Vec<Rc<Pat>>], q: &[Rc<Pat>], c: usize) -> bool {
        let pcells: Vec<Option<SliceCell>> = (p.iter())
            .map(|r| cell(&r[c], &mut self.interned))
            .collect();
        let qcell = cell(&q[c], &mut self.interned);
        let mut cells: Vec<&SliceCell> = pcells.iter().flatten().collect();
        cells.extend(&qcell);
        let split = split_lengths(&cells);
        let wild = self.wild.clone();
        let with = |row: &[Rc<Pat>], cells: &[Rc<Pat>]| [&row[..c], cells, &row[c + 1..]].concat();
        let classes = (split.exact.iter().map(|&n| SliceLen::Exactly(n))).chain(split.var);
        for len in classes {
            // Past the bound the answer is not read (`too_large`): the class is not made.
            if self.steps > MAX_COVERAGE {
                return false;
            }
            let fill = vec![wild.clone(); len.arity()];
            let qc = match &qcell {
                None => fill.clone(),
                Some(qc) => match qc.at(len, &wild) {
                    Some(elems) => elems,
                    None => continue,
                },
            };
            let rows = (p.iter().zip(&pcells))
                .filter_map(|(r, pc)| match pc {
                    None => r[c].is_any().then(|| with(r, &fill)),
                    Some(pc) => pc.at(len, &wild).map(|elems| with(r, &elems)),
                })
                .collect();
            if self.is_useful(rows, with(q, &qc)) {
                return true;
            }
        }
        split.gap.is_some() && qcell.is_none() && self.useful_default(p, q, c)
    }

    /// `U(p, q)` at a string position, where no set of literals covers the type: the rows of
    /// `p` holding `q`'s literal there (`_` or that literal), or with `_` there when `q` has
    /// `_`.
    fn useful_str(&mut self, p: &[Vec<Rc<Pat>>], q: &[Rc<Pat>], c: usize) -> bool {
        let rows = (p.iter())
            .filter(|r| r[c].is_any() || Rc::ptr_eq(&r[c], &q[c]))
            .map(|r| [&r[..c], &r[c + 1..]].concat())
            .collect();
        self.is_useful(rows, [&q[..c], &q[c + 1..]].concat())
    }

    /// `U(p, q)` at an integer or `char` position: the values `q` holds there cut at every
    /// interval end of `p`'s, each part with the rows of `p` holding it.
    fn useful_int(&mut self, p: &[Vec<Rc<Pat>>], q: &[Rc<Pat>], c: usize) -> bool {
        let interval = |x: &Pat| match x {
            Pat::Int { lo, hi, .. } | Pat::Char { lo, hi, .. } => Some((*lo, *hi)),
            _ => None,
        };
        let chars =
            (p.iter().map(|r| &r[c]).chain([&q[c]])).any(|x| matches!(**x, Pat::Char { .. }));
        let dom: Vec<(i128, i128)> = match chars {
            true => CHAR_DOM.to_vec(),
            false => (p.iter().map(|r| &r[c]).chain([&q[c]]))
                .find_map(|x| match **x {
                    Pat::Int {
                        dom: Some((l, h, _)),
                        ..
                    } => Some(vec![(l, h)]),
                    _ => None,
                })
                .unwrap_or_else(|| vec![(-(1i128 << 64), 1i128 << 64)]),
        };
        let (qlo, qhi) = interval(&q[c]).unwrap_or((i128::MIN, i128::MAX));
        // Each part of the domain starts a window. Its end needs no cut: an interval ending
        // there cuts after it, and a window running past it, with none, holds what the values
        // before the end do.
        let mut cuts: Vec<i128> = dom.iter().map(|&(l, _)| l).collect();
        cuts.extend(
            p.iter()
                .filter_map(|r| interval(&r[c]))
                .flat_map(|(l, h)| [l, h + 1]),
        );
        cuts.extend([qlo, qhi.saturating_add(1)]);
        cuts.sort_unstable();
        cuts.dedup();
        let in_dom = |v: i128| dom.iter().any(|&(l, h)| l <= v && v <= h);
        let mut tried: HashSet<Vec<usize>> = HashSet::new();
        let tail = [&q[..c], &q[c + 1..]].concat();
        for w in cuts.windows(2) {
            let (lo, hi) = (w[0], w[1] - 1);
            if lo < qlo || hi > qhi || !in_dom(lo) {
                continue;
            }
            let held: Vec<usize> = (0..p.len())
                .filter(|&i| match interval(&p[i][c]) {
                    Some((l, h)) => l <= lo && hi <= h,
                    None => p[i][c].is_any(),
                })
                .collect();
            if !tried.insert(held.clone()) {
                continue;
            }
            let rows = (held.iter())
                .map(|&i| [&p[i][..c], &p[i][c + 1..]].concat())
                .collect();
            if self.is_useful(rows, tail.clone()) {
                return true;
            }
        }
        false
    }

    fn path_clone(&self) -> HashMap<Occ, Step> {
        (self.path.iter())
            .map(|(o, s)| {
                let s = match s {
                    Step::Variant(v, n) => Step::Variant(v.clone(), *n),
                    Step::Bool(b) => Step::Bool(*b),
                    Step::Int(v) => Step::Int(v.clone()),
                    Step::Char(c) => Step::Char(*c),
                    Step::Struct(n, fs) => Step::Struct(n.clone(), fs.clone()),
                    Step::Array(n) => Step::Array(*n),
                    Step::Slice(len) => Step::Slice(*len),
                    Step::Str(s) => Step::Str(s.clone()),
                };
                (o.clone(), s)
            })
            .collect()
    }

    /// Explores `rows` with `step` taken at `occ` (none when `None`).
    fn under(&mut self, occ: &Occ, step: Option<Step>, occs: &[Occ], rows: Vec<Row>) {
        match step {
            Some(s) => self.path.insert(occ.clone(), s),
            None => self.path.remove(occ),
        };
        self.explore(occs, rows);
        self.path.remove(occ);
    }

    /// Splits `rows` (the first not all `_`, every position tested by some row) at the first
    /// position.
    fn split(&mut self, occs: &[Occ], rows: &[Row]) {
        let c = 0;
        if rows.iter().any(|r| matches!(*r.pats[c], Pat::Or(_))) {
            let rows = (rows.iter()).flat_map(|r| expand_or_row(r, c)).collect();
            return self.explore(occs, rows);
        }
        let occ = &occs[c];
        let wild = self.wild.clone();
        let with_fields = |n: usize| {
            let mut o = occs[..c].to_vec();
            o.extend((0..n as u32).map(|i| {
                let mut f = occ.clone();
                f.push(i);
                f
            }));
            o.extend_from_slice(&occs[c + 1..]);
            o
        };
        let mut rest = occs.to_vec();
        rest.remove(c);
        if rows.iter().any(|r| is_slice(&r.pats[c])) {
            return self.slices(occ, (occs, &rest), rows, c);
        }
        let first = (rows.iter().map(|r| r.pats[c].clone()))
            .find(|p| !p.is_any())
            .expect("a tested position");
        match &*first {
            Pat::Struct {
                st,
                written,
                fields,
                ..
            } => {
                let fill = vec![wild; fields.len()];
                let srows = (rows.iter())
                    .filter_map(|r| match &*r.pats[c] {
                        Pat::Struct { st: s, args, .. } if s == st => Some(r.replace(c, args)),
                        Pat::Any(_) => Some(r.replace(c, &fill)),
                        _ => None,
                    })
                    .collect();
                let step = Step::Struct(written.clone(), fields.clone());
                self.under(occ, Some(step), &with_fields(fields.len()), srows);
            }
            Pat::Array { args, .. } => {
                let len = args.len();
                let fill = vec![wild; len];
                let srows = (rows.iter())
                    .filter_map(|r| match &*r.pats[c] {
                        Pat::Array { args, .. } if args.len() == len => Some(r.replace(c, args)),
                        Pat::Any(_) => Some(r.replace(c, &fill)),
                        _ => None,
                    })
                    .collect();
                self.under(occ, Some(Step::Array(len)), &with_fields(len), srows);
            }
            Pat::Ctor { en, .. } => {
                let variants = &self.enums[en];
                let named: HashSet<&str> = (rows.iter())
                    .filter_map(|r| match &*r.pats[c] {
                        Pat::Ctor { en: e, variant, .. } if e == en => Some(variant.as_str()),
                        _ => None,
                    })
                    .collect();
                let mut default_done = false;
                for (v, arity) in variants {
                    let step = Some(Step::Variant(v.clone(), *arity));
                    if named.contains(v.as_str()) {
                        let fill = vec![wild.clone(); *arity];
                        let srows = (rows.iter())
                            .filter_map(|r| match &*r.pats[c] {
                                Pat::Ctor {
                                    en: e,
                                    variant,
                                    args,
                                    ..
                                } if e == en && variant == v => Some(r.replace(c, args)),
                                Pat::Any(_) => Some(r.replace(c, &fill)),
                                _ => None,
                            })
                            .collect();
                        self.under(occ, step, &with_fields(*arity), srows);
                    } else if !default_done {
                        default_done = true;
                        let drows = (rows.iter())
                            .filter(|r| r.pats[c].is_any())
                            .map(|r| r.replace(c, &[]))
                            .collect();
                        self.under(occ, step, &rest, drows);
                    }
                }
            }
            Pat::Bool(..) => {
                let branch = |b: bool| -> Vec<Row> {
                    (rows.iter())
                        .filter(|r| match *r.pats[c] {
                            Pat::Any(_) => true,
                            Pat::Bool(x, _) => x == b,
                            _ => false,
                        })
                        .map(|r| r.replace(c, &[]))
                        .collect()
                };
                for b in [true, false] {
                    self.under(occ, Some(Step::Bool(b)), &rest, branch(b));
                }
            }
            Pat::Int { .. } | Pat::Char { .. } => self.int(occ, &rest, rows, c),
            Pat::Str { .. } => self.strs(occ, &rest, rows, c),
            Pat::Slice { .. } => unreachable!("a slice position is `slices`'s"),
            Pat::Any(_) | Pat::Or(_) | Pat::At(..) => unreachable!("a tested position"),
        }
    }

    /// A slice position (a byte-string literal there the slice of its bytes): its classes of
    /// lengths (`split_lengths`) in order of their least length, each with the rows holding it,
    /// the position replaced by the class's elements, and the lengths no class holds with the
    /// rows of `_`, shown by the least of them.
    fn slices(&mut self, occ: &Occ, (occs, rest): (&[Occ], &[Occ]), rows: &[Row], c: usize) {
        let cells: Vec<Option<SliceCell>> = (rows.iter())
            .map(|r| cell(&r.pats[c], &mut self.interned))
            .collect();
        let split = split_lengths(&cells.iter().flatten().collect::<Vec<_>>());
        let mut classes: Vec<(usize, Option<SliceLen>)> = (split.exact.iter())
            .map(|&n| (n, Some(SliceLen::Exactly(n))))
            .chain(split.var.map(|len| (len.arity(), Some(len))))
            .chain(split.gap.map(|n| (n, None)))
            .collect();
        classes.sort_by_key(|class| class.0);
        let wild = self.wild.clone();
        for (least, class) in classes {
            // Past the bound nothing more is searched (`explore`): the class is not made.
            if self.steps > MAX_COVERAGE {
                return;
            }
            let Some(len) = class else {
                let drows = (rows.iter())
                    .filter(|r| r.pats[c].is_any())
                    .map(|r| r.replace(c, &[]))
                    .collect();
                let step = Step::Slice(SliceLen::Exactly(least));
                self.under(occ, Some(step), rest, drows);
                continue;
            };
            let fill = vec![wild.clone(); len.arity()];
            let srows = (rows.iter().zip(&cells))
                .filter_map(|(r, cell)| match cell {
                    None => r.pats[c].is_any().then(|| r.replace(c, &fill)),
                    Some(cell) => cell.at(len, &wild).map(|elems| r.replace(c, &elems)),
                })
                .collect();
            let mut o = occs[..c].to_vec();
            o.extend(len.steps().map(|s| {
                let mut f = occ.clone();
                f.push(s);
                f
            }));
            o.extend_from_slice(&occs[c + 1..]);
            self.under(occ, Some(Step::Slice(len)), &o, srows);
        }
    }

    /// An integer or `char` position: its type's values cut at every row's interval ends into
    /// segments (adjacent ones held by the same rows merged), in order of the first row holding
    /// each, then the values no interval holds.
    fn int(&mut self, occ: &Occ, rest: &[Occ], rows: &[Row], c: usize) {
        let chars = (rows.iter()).any(|r| matches!(*r.pats[c], Pat::Char { .. }));
        let mut dom: Option<Vec<(i128, i128)>> = chars.then(|| CHAR_DOM.to_vec());
        let mut name = "char";
        let mut kept: Vec<(&Row, Option<Interval>)> = Vec::new();
        for r in rows {
            let iv = match (&*r.pats[c], chars) {
                (Pat::Int { lo, hi, dom: d, .. }, false) => {
                    if dom.is_none()
                        && let Some((l, h, n)) = *d
                    {
                        dom = Some(vec![(l, h)]);
                        name = n;
                    }
                    Some((*lo, *hi, None, Span::default()))
                }
                (Pat::Char { lo, hi, .. }, true) => Some((*lo, *hi, None, Span::default())),
                (Pat::Any(_), _) => None,
                _ => continue,
            };
            kept.push((r, iv));
        }
        let known = dom.is_some();
        let dom = dom.unwrap_or_else(|| vec![(-(1i128 << 64), 1i128 << 64)]);
        let mut cuts: Vec<i128> = dom.iter().flat_map(|&(l, h)| [l, h + 1]).collect();
        cuts.extend(
            kept.iter()
                .filter_map(|k| k.1)
                .flat_map(|(l, h, ..)| [l, h + 1]),
        );
        cuts.sort_unstable();
        cuts.dedup();
        let seg_of = |v: i128| cuts.partition_point(|&x| x <= v) - 1;
        let nseg = cuts.len() - 1;
        let mut first: Vec<Option<FirstRow>> = vec![None; nseg];
        for (i, (_, iv)) in kept.iter().enumerate() {
            if let Some((l, h, suf, s)) = *iv {
                for f in &mut first[seg_of(l)..=seg_of(h)] {
                    f.get_or_insert((i, suf, s));
                }
            }
        }
        let mut seg_rows: Vec<Vec<Row>> = vec![Vec::new(); nseg];
        let mut drows = Vec::new();
        for (r, iv) in &kept {
            let row = r.replace(c, &[]);
            let segs = match iv {
                Some((l, h, ..)) => seg_of(*l)..seg_of(*h) + 1,
                None => 0..nseg,
            };
            for k in segs.filter(|k| first[*k].is_some()) {
                seg_rows[k].push(row.clone());
            }
            if iv.is_none() {
                drows.push(row);
            }
        }
        let in_dom = |v: i128| dom.iter().any(|&(l, h)| l <= v && v <= h);
        let mut segs: Vec<(i128, usize, Vec<Row>)> = Vec::new();
        let mut gap = None;
        let mut last_hi = None;
        for k in (0..nseg).filter(|k| in_dom(cuts[*k])) {
            let (lo, hi) = (cuts[k], cuts[k + 1] - 1);
            let Some(f) = first[k] else {
                gap.get_or_insert(lo);
                last_hi = None;
                continue;
            };
            let srows = std::mem::take(&mut seg_rows[k]);
            if let Some(last) = segs.last_mut()
                && last_hi == Some(lo - 1)
                && last.2 == srows
            {
                last.1 = last.1.min(f.0);
                last_hi = Some(hi);
                continue;
            }
            last_hi = Some(hi);
            segs.push((lo, f.0, srows));
        }
        segs.sort_by_key(|s| (s.1, s.0));
        let (min, max) = (dom[0].0, dom[dom.len() - 1].1);
        let step = |v: i128| match () {
            _ if chars => Step::Char(
                (u32::try_from(v).ok())
                    .and_then(char::from_u32)
                    .unwrap_or_default(),
            ),
            _ if known && v == min => Step::Int(format!("{name}::MIN")),
            _ if known && v == max => Step::Int(format!("{name}::MAX")),
            _ => Step::Int(v.to_string()),
        };
        for (lo, _, srows) in segs {
            self.under(occ, Some(step(lo)), rest, srows);
        }
        if gap.is_some() {
            let shown = gap.filter(|_| known).map(step);
            self.under(occ, shown, rest, drows);
        }
    }

    /// A string position: each literal, in order of the first row naming it, with the rows
    /// holding it (`_` or that literal), then the strings no literal is, with the rows of `_`.
    /// The rows are split in one pass, as the compiler's `strs` splits them.
    fn strs(&mut self, occ: &Occ, rest: &[Occ], rows: &[Row], c: usize) {
        let mut lits: Vec<(Rc<Pat>, Vec<Row>)> = Vec::new();
        let mut index: HashMap<*const Pat, usize> = HashMap::new();
        let mut drows: Vec<Row> = Vec::new();
        for r in rows {
            let p = &r.pats[c];
            if p.is_any() {
                let row = r.replace(c, &[]);
                for (_, srows) in &mut lits {
                    srows.push(row.clone());
                }
                drows.push(row);
            } else if matches!(**p, Pat::Str { .. }) {
                // A literal's rows start with the `_` rows before it.
                let k = *index.entry(Rc::as_ptr(p)).or_insert_with(|| {
                    lits.push((p.clone(), drows.clone()));
                    lits.len() - 1
                });
                lits[k].1.push(r.replace(c, &[]));
            }
        }
        for (lit, srows) in lits {
            let Pat::Str { value, bytes, .. } = &*lit else {
                unreachable!("a string literal")
            };
            let step = Step::Str(str_written(value, *bytes));
            self.under(occ, Some(step), rest, srows);
        }
        self.under(occ, None, rest, drows);
    }
}

/// `row` once per alternative of its or-pattern at column `c`.
fn expand_or_row(row: &Row, c: usize) -> Vec<Row> {
    let mut alts = Vec::new();
    alternatives(&row.pats[c], &mut alts);
    (alts.into_iter())
        .map(|p| {
            let mut r = row.clone();
            r.pats[c] = p;
            r
        })
        .collect()
}

/// The value `path` chose at `occ` and under it, written as a pattern.
fn show(env: &Env, occ: &mut Occ, path: &HashMap<Occ, Step>) -> String {
    let parts = |occ: &mut Occ, n: usize| -> Vec<String> {
        (0..n as u32)
            .map(|i| {
                occ.push(i);
                let s = show(env, occ, path);
                occ.pop();
                s
            })
            .collect()
    };
    match path.get(occ) {
        Some(Step::Variant(v, n)) => {
            let name = env.variant_shown(v);
            if *n == 0 {
                return name;
            }
            format!("{name}({})", parts(occ, *n).join(", "))
        }
        Some(Step::Bool(b)) => b.to_string(),
        Some(Step::Char(c)) => format!("'{}'", encode_char(*c)),
        Some(Step::Int(v)) => v.clone(),
        // A tuple (its pattern written `(_, _)`) or a tuple struct (`N(_, _)`) by its
        // components, in order.
        Some(Step::Struct(name, fields)) if let Some((head, _)) = name.split_once('(') => {
            format!("{head}({})", parts(occ, fields.len()).join(", "))
        }
        // A struct by the fields some arm tests, then `..` for the others.
        Some(Step::Struct(name, fields)) => {
            let mut shown: Vec<String> = (fields.iter().zip(parts(occ, fields.len())))
                .filter(|(_, s)| s != "_")
                .map(|(f, s)| format!("{f}: {s}"))
                .collect();
            if shown.len() < fields.len() {
                shown.push("..".to_string());
            }
            format!("{name} {{ {} }}", shown.join(", "))
        }
        Some(Step::Array(len)) => format!("[{}]", parts(occ, *len).join(", ")),
        // A slice by its elements, a class of every length from its arity on with `..` between
        // those from the start and those from the end.
        Some(Step::Slice(len)) => {
            let mut shown: Vec<String> = (len.steps())
                .map(|step| {
                    occ.push(step);
                    let s = show(env, occ, path);
                    occ.pop();
                    s
                })
                .collect();
            if let SliceLen::AtLeast(p, _) = len {
                shown.insert(*p, "..".to_string());
            }
            format!("[{}]", shown.join(", "))
        }
        Some(Step::Str(s)) => s.clone(),
        None => "_".to_string(),
    }
}
