//! Declared interfaces (R-Interface, decision 634): a `pub fn`'s committed `.iface`
//! entry read back as the summary every caller sees instead of its body's, and the order in
//! which a body's inferred interface must stay below its declaration. The reader is the
//! printer's inverse (`iface.rs`): `parse(render(s))` renders as `render(s)` for every summary.

use std::sync::Arc;

use super::holders::PosKind;
use super::ifacetext::{self, EVERYTHING, HOLDS_BORROW, NOTHING_HELD, Order, STORES_IN};
use super::sigtext::{abort_cause, cap_eff};
use super::*;

/// A function interface read back from its lines: the summary callers see, the ambient atoms
/// it may perform, `diverge` among them (the divergence call graph reads those lines itself,
/// `ifacetext::entry_ambient`), and its `bound` lines, which the signature fixes but for whether
/// the `Panic` of a capability parameter it leaves to inference must halt (`halts`, by
/// parameter).
#[derive(Clone, Debug)]
pub(in crate::check) struct Declared {
    pub(in crate::check) summary: InstSummary,
    pub(in crate::check) ambient: BTreeSet<String>,
    bounds: Vec<String>,
    halts: BTreeMap<usize, bool>,
}

impl Declared {
    /// Summary `summary` of a body performing `ambient`, whose bounds are compared elsewhere.
    pub(in crate::check) fn unbounded(summary: InstSummary, ambient: BTreeSet<String>) -> Self {
        Declared {
            summary,
            ambient,
            bounds: Vec::new(),
            halts: BTreeMap::new(),
        }
    }
}

/// How a `bound` line says so (`Checker::render_bound`).
const HALTS: &str = " { panic: terminal }";

/// Whether `lines`, a `pub` function's entry, say that the `Panic` supplied for `p` must halt.
fn states_halt(p: &CapParam, lines: &[&str]) -> bool {
    lines.iter().any(|l| {
        (l.strip_prefix("bound "))
            .and_then(|l| l.strip_prefix(p.name.as_str()))
            .and_then(|l| l.strip_prefix(": "))
            .and_then(|l| l.strip_prefix(cap_eff(p).as_str()))
            .is_some_and(|l| l.starts_with(HALTS))
    })
}

/// What a line of interface text failed on: its index among the entry's lines and why.
pub(in crate::check) type Unread = (usize, String);

/// The lines and the parameters a function's interface names, for reading it back.
struct Names<'a> {
    caps: &'a [CapParam],
    params: &'a [Param],
}

impl Names<'_> {
    fn cap(&self, s: &str) -> Result<usize, String> {
        position(s, self.caps.iter().map(|c| c.name.as_str()))
            .ok_or_else(|| format!("`{s}` is no capability parameter"))
    }
    fn param(&self, s: &str) -> Result<usize, String> {
        position(s, self.params.iter().map(|p| p.name.as_str()))
            .ok_or_else(|| format!("`{s}` is no parameter"))
    }
    fn caps(&self, s: &str) -> Result<BTreeSet<usize>, String> {
        split_list(s).into_iter().map(|c| self.cap(c)).collect()
    }
    fn params(&self, s: &str) -> Result<BTreeSet<usize>, String> {
        split_list(s).into_iter().map(|c| self.param(c)).collect()
    }
}

/// The index of the name that prints as `s` (`iface::nth`: `self` for a method's receiver,
/// `#i` past the end).
fn position<'a>(s: &str, names: impl Iterator<Item = &'a str>) -> Option<usize> {
    let names: Vec<&str> = names.collect();
    if let Some(i) = s.strip_prefix('#').and_then(|i| i.parse::<usize>().ok()) {
        return (i >= names.len()).then_some(i);
    }
    names.iter().position(|n| match *n {
        crate::syntax::SELF_PARAM => s == "self",
        n => n == s,
    })
}

/// `a, b, c` at its commas: no element of a list an interface line prints (names, regions,
/// effect atoms, field paths, `c.op wider than k`) holds a comma or a bracket; a row, whose
/// wildcard does, is read by `atoms::parse_row`.
fn split_list(s: &str) -> Vec<&str> {
    match s.trim() {
        "" => Vec::new(),
        s => s.split(',').map(str::trim).collect(),
    }
}

/// The storage a line names, as `Storage` prints it.
fn storage_list(s: &str) -> BTreeSet<Storage> {
    (split_list(s).into_iter())
        .map(
            |x| match (x.strip_prefix("type "), x.strip_prefix("allocator ")) {
                (Some(t), _) => Storage::Param(t.into()),
                (_, Some(a)) => Storage::Allocator(a.into()),
                _ => Storage::Region(x.into()),
            },
        )
        .collect()
}

/// The capability parameters of the type of callback parameter `p`.
pub(in crate::check) fn fn_caps(p: Option<&Param>) -> &[CapParam] {
    match p.map(|p| &p.ty) {
        Some(Ty::Fn(t)) => &t.caps,
        _ => &[],
    }
}

/// `{a, b}` without its braces.
fn braced(s: &str) -> Result<&str, String> {
    (s.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
        .ok_or_else(|| format!("`{s}` is no `{{…}}` list"))
}

fn kind(s: &str) -> Result<Kind, String> {
    Kind::from_name(s).ok_or_else(|| format!("`{s}` is no clause kind"))
}

fn edges(s: &str) -> Result<Edges, String> {
    let mut e = Edges::default();
    for x in split_list(braced(s)?) {
        match x {
            "A" => e.a = true,
            "S" => e.s = true,
            _ => return Err(format!("`{x}` is no edge")),
        }
    }
    Ok(e)
}

/// `c.op` as its capability and op.
fn cap_op<'s>(n: &Names, s: &'s str) -> Result<(usize, &'s str), String> {
    let (c, op) = s
        .split_once('.')
        .ok_or_else(|| format!("`{s}` names no op"))?;
    Ok((n.cap(c)?, op))
}

/// One cause of a fact as `sigtext::render_fact` prints it.
fn cause(n: &Names, p: &str) -> Result<Cause, String> {
    if let Some(c) = p.strip_suffix(" resumes elsewhere") {
        return Ok(Cause::Moves(n.cap(c)?, Via::Resume));
    }
    if let Some(x) = p.strip_suffix(" holds its arguments across a migration") {
        let (i, op) = cap_op(n, x)?;
        return Ok(Cause::Moves(i, Via::HoldsArgs(op.into())));
    }
    if let Some(x) = p.strip_suffix(" pins its callback argument") {
        let (i, op) = cap_op(n, x)?;
        return Ok(Cause::Moves(i, Via::PinsArgs(op.into())));
    }
    if let Some(x) = p.strip_suffix(" moves its callback argument's abort") {
        let (i, op) = cap_op(n, x)?;
        return Ok(Cause::Moves(i, Via::AbortsArgs(op.into())));
    }
    if let Some((c, r)) = p.split_once(" row wider than ") {
        let atoms = parse_row(r).ok_or_else(|| format!("`{r}` is no row"))?;
        return Ok(Cause::Cap(n.cap(c)?, Narrowing::Row(atoms)));
    }
    if let Some((x, k)) = p.split_once(" wider than ") {
        let (i, op) = cap_op(n, x)?;
        return Ok(Cause::Cap(i, Narrowing::Kind(op.into(), kind(k)?)));
    }
    if let Some((c, a)) = p.split_once(" not ") {
        if let Some(x) = a.strip_prefix("inside(").and_then(|x| x.strip_suffix(')')) {
            return Ok(Cause::Cap(n.cap(c)?, Narrowing::Inside(Inside::of(x))));
        }
        let attr = (BoundAttr::ALL.into_iter())
            .find(|x| x.keyword() == a)
            .ok_or_else(|| format!("`{a}` is no bound attribute"))?;
        return Ok(Cause::Cap(n.cap(c)?, Narrowing::Attr(attr)));
    }
    Err(format!("`{p}` is no fact"))
}

/// A fact as `sigtext::render_fact` prints it: `no`, `always`, or causes joined by ` | `.
fn fact(n: &Names, s: &str) -> Result<Fact, String> {
    match s {
        "no" => Ok(Fact::new()),
        "always" => Ok(fixed()),
        _ => s.split(" | ").map(|p| cause(n, p)).collect(),
    }
}

fn footprint(n: &Names, s: &str) -> Result<Footprint, String> {
    use super::Step;
    if s == "everything" {
        return Ok(Footprint::All);
    }
    // A path of fields, `.[..]` after them when it is the element storage they hold, `.[i]`
    // when it is the slot of it at parameter `i`.
    let path = |p: &str| -> Result<Vec<Step>, String> {
        let (fields, elems) = match p.strip_suffix(']').and_then(|q| q.rsplit_once('[')) {
            Some((f, "..")) => (f, Some(Step::Elems)),
            Some((f, i)) => (f, Some(Step::Slot(n.param(i)?, i.into()))),
            None => (p, None),
        };
        let fields = fields.split('.').filter(|f| !f.is_empty()).map(Step::field);
        Ok(fields.chain(elems).collect())
    };
    let paths = split_list(braced(s)?).into_iter();
    Ok(Footprint::Paths(paths.map(path).collect::<Result<_, _>>()?))
}

/// What an interface says each parameter it speaks of may come to hold (`InstSummary::gains`;
/// `None`, anything), and the parameters whose own borrow the result may
/// (`InstSummary::returned`), `None` where the signature leaves it no such question.
type Stores = (
    BTreeMap<usize, Option<BTreeSet<usize>>>,
    Option<BTreeSet<usize>>,
);

/// `Stores` as a caller's summary has them: a parameter absent may come to hold anything.
fn read_stores((gains, returned): Stores) -> (BTreeMap<usize, BTreeSet<usize>>, BTreeSet<usize>) {
    let gains = (gains.into_iter()).filter_map(|(i, from)| Some((i, from?)));
    (gains.collect(), returned.unwrap_or_default())
}

impl<'p> Checker<'p> {
    /// Whether a function's interface says what may come to be held by what a parameter of type
    /// `t` points to: where an `&mut` in it leads to something that can hold a borrow.
    fn told_of(&self, t: &Ty, tps: TParams<'_>) -> bool {
        let at = self.holder_positions(t);
        self.idx.has_mut_borrow_with(t, tps)
            && (at.opaque
                || (at.list.iter())
                    .any(|p| p.kind == PosKind::Mut && self.idx.carries_borrow(&p.ty)))
    }

    /// `f`'s `gains` and `returned` in summary `s` as its interface states them (R-Interface): of
    /// the parameters it says so of (`told_of`), each other whose type can carry a borrow, and
    /// itself where it has parts to store between (`borrows_beside`). It never speaks of any other
    /// (a cell behind a shared borrow, a callback), which may come to hold anything, as to a
    /// caller here. A result that is no type parameter's value, or of a function with no borrowed
    /// parameter, borrows what its type says. Judged on the signature alone, so every reader of it
    /// agrees: a parameter bound `owned` holds no borrow, one bound `copy` no `&mut` (R-TypeBound
    /// clause 3).
    pub(in crate::check) fn told_stores(&self, f: &FnDecl, s: &InstSummary) -> Stores {
        let tps = TParams::from(&f.tparams[..]);
        let owned: Vec<(String, Ty)> = (f.tparams.iter())
            .filter(|t| t.bound.owned)
            .map(|t| (t.name.clone(), Ty::Unit))
            .collect();
        let tys: Vec<Ty> = f.params.iter().map(|p| p.ty.subst_ty(&owned)).collect();
        let hands = |i: usize, j: &usize| {
            tys.get(*j).is_some_and(|t| match *j == i {
                true => self.idx.borrows_beside(t),
                false => !matches!(t, Ty::Fn(_)) && self.idx.carries_borrow(t),
            })
        };
        let gains = (tys.iter().enumerate())
            .filter(|(_, t)| !matches!(t, Ty::Fn(_)) && self.told_of(t, tps))
            .map(|(i, _)| {
                let from = (s.gains.get(&i))
                    .map(|from| from.iter().copied().filter(|j| hands(i, j)).collect());
                (i, from)
            })
            .collect();
        let ret = f.ret.subst_ty(&owned);
        let asked = self.idx.carries_borrow(&ret)
            && !self.borrows_concretely(&ret)
            && f.params.iter().any(|p| self.lends(&p.ty));
        (gains, asked.then(|| s.returned.clone()))
    }

    /// Function `n`'s declared summary (R-Interface): its committed `pub fn` entry read back,
    /// once per check. An entry that does not read back, or an import's of another signature, is
    /// reported (R-Interface), and its callers read the body's summary meanwhile, or assume the
    /// bounds alone where no body was loaded.
    pub(in crate::check) fn declared_summary(&self, n: &'p str) -> Option<Arc<InstSummary>> {
        if let Some(s) = self.declared.borrow().get(n) {
            return s.clone();
        }
        let interfaces = &self.idx.program().interfaces;
        let read = interfaces.entries.get(n).and_then(|e| {
            let f = self.idx.fn_decl(n)?;
            if interfaces.imports.contains(&f.span.file)
                && self.fn_header_of(n).as_ref() != Some(&e.header)
            {
                return None;
            }
            let lines: Vec<&str> = e.lines.iter().map(String::as_str).collect();
            Some(Arc::new(self.read_interface(f, &lines).ok()?.summary))
        });
        self.declared.borrow_mut().insert(n, read.clone());
        read
    }

    /// Function `f`'s interface lines (`weir interface`'s, without the header) read back over
    /// its signature: the summary they state. The `bound` lines are kept as written: the
    /// signature decides them but for `halts` (`below` compares them), and a caller reads the
    /// bounds the two declare.
    pub(in crate::check) fn read_interface(
        &self,
        f: &FnDecl,
        lines: &[&str],
    ) -> Result<Declared, Unread> {
        let n = Names {
            caps: &f.caps,
            params: &f.params,
        };
        // Every component starts at its bottom, the declared bounds at the signature's; each
        // callback parameter's is its `callback` line's, which it must have (below).
        let bounds = self.bounds_halting(Callee::of_fn(f), |p| states_halt(p, lines));
        let mut top = optimistic(&self.idx, &f.params, bounds);
        // A parameter the interface may say so of, but does not, comes to hold nothing
        // (`told_stores`); a result with no line may borrow every one that is a borrow.
        let none = (0..f.params.len()).map(|i| (i, BTreeSet::new()));
        top.gains = none.collect();
        top.unstored = BTreeSet::new();
        let borrowed = (f.params.iter().enumerate()).filter(|(_, p)| self.lends(&p.ty));
        top.returned = borrowed.map(|(i, _)| i).collect();
        (top.gains, top.returned) = read_stores(self.told_stores(f, &top));
        let mut callbacks = vec![false; f.params.len()];
        let mut d = Declared {
            summary: top.clone(),
            ambient: BTreeSet::new(),
            bounds: Vec::new(),
            halts: (f.caps.iter().enumerate())
                .filter(|(_, p)| f.public && p.infers_halt())
                .map(|(i, p)| (i, states_halt(p, lines)))
                .collect(),
        };
        let fns = |i: usize| matches!(f.params.get(i).map(|p| &p.ty), Some(Ty::Fn(_)));
        for (at, l) in lines.iter().enumerate() {
            self.read_line(&n, &mut d, &top, l, &mut callbacks)
                .map_err(|e| (at, e))?;
        }
        if let Some(i) = (0..f.params.len()).find(|&i| fns(i) != callbacks[i]) {
            let p = &f.params[i].name;
            let why = match fns(i) {
                true => format!("callback parameter `{p}` has no `callback` line"),
                false => format!("`{p}` is no callback parameter"),
            };
            return Err((lines.len(), why));
        }
        Ok(d)
    }

    fn read_line(
        &self,
        n: &Names,
        d: &mut Declared,
        top: &InstSummary,
        l: &str,
        callbacks: &mut [bool],
    ) -> Result<(), String> {
        let s = &mut d.summary;
        if l.starts_with("bound ") {
            d.bounds.push(l.to_string());
        } else if let Some(atoms) = ifacetext::ambient_line(l) {
            d.ambient.extend(atoms);
        } else if let Some(r) = l.strip_prefix("migrates: ") {
            s.migrates = fact(n, r)?;
        } else if let Some(r) = l.strip_prefix("scheduling point: ") {
            s.sched = fact(n, r)?;
        } else if let Some(r) = l.strip_prefix("aborts: ") {
            for x in split_list(r) {
                let (c, f) = match x.split_once(" wider than ") {
                    Some((x, k)) => (x, Some(kind(k)?)),
                    None => (x, None),
                };
                let (i, op) = cap_op(n, c)?;
                let cause = match (op, f) {
                    ("*", None) => Cause::Fixed,
                    (op, k) => {
                        let k = k
                            .or_else(|| abort_cause(top.bounds.get(i), op))
                            .ok_or_else(|| format!("`{c}` cannot abort"))?;
                        Cause::Cap(i, Narrowing::Kind(op.into(), k))
                    }
                };
                s.aborts.entry(i).or_default().insert(cause);
            }
        } else if let Some(r) = l.strip_prefix("pauses: ") {
            for c in split_list(r) {
                let (i, op) = cap_op(n, c)?;
                let k = top.bounds.get(i).and_then(|b| b.assumed().kinds.get(op));
                if !k.is_some_and(|k| k.suspends()) {
                    return Err(format!("`{c}` cannot pause"));
                }
                s.pauses.entry(i).or_default().insert(op.to_string());
            }
        } else if let Some(r) = l.strip_prefix("holds the loan of ") {
            let (c, f) = (r.split_once(" at a scheduling point: "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            s.holds_loans.insert(n.cap(c)?, fact(n, f)?);
        } else if let Some(r) = l.strip_prefix("holds the token of ") {
            let (c, f) = (r.split_once(" across its migration: "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            s.holds_tokens.insert(n.cap(c)?, fact(n, f)?);
        } else if let Some(r) = l.strip_prefix("holds the free of a frame chunk of ") {
            let (c, f) = (r.split_once(" across its move: "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            s.holds_frames.insert(n.cap(c)?, fact(n, f)?);
        } else if let Some(r) = l.strip_prefix("carries an abort through ") {
            let (c, f) = (r.split_once(" across a move: "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            s.holds_aborts.insert(n.cap(c)?, fact(n, f)?);
        } else if let Some((of, by)) = l.split_once(ifacetext::BESIDE_TASKS) {
            let entered = match of.strip_prefix(ifacetext::CALLS) {
                Some(g) => {
                    n.param(g)?;
                    Entered::Callback(g.to_string())
                }
                None => {
                    let c = (of.strip_prefix(ifacetext::ENTERS))
                        .ok_or_else(|| format!("`{l}` is no interface line"))?;
                    Entered::Cap(n.cap(c)?)
                }
            };
            let mut writers = BTreeSet::new();
            for w in split_list(by) {
                if let Some(g) = w.strip_prefix(ifacetext::CALLING) {
                    n.param(g)?;
                    writers.insert(PutBy::Callback(g.to_string()));
                    continue;
                }
                match w.strip_prefix(ifacetext::THROUGH) {
                    Some(ifacetext::A_BACKING) => _ = writers.insert(PutBy::Backing),
                    Some(d) => _ = writers.insert(PutBy::Cap(n.cap(d)?)),
                    None => writers.extend(storage_list(w).into_iter().map(PutBy::Own)),
                }
            }
            s.beside_tasks.insert(entered, writers);
        } else if let Some(r) = l.strip_prefix("holds ") {
            let (p, f) = (r.split_once(" across a migration: "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            s.holds_params.insert(n.param(p)?, fact(n, f)?);
        } else if let Some(r) = l.strip_prefix(ENTERS_BACKINGS) {
            s.enters_backings = n.params(r)?;
        } else if let Some(r) = l.strip_prefix("writes through ") {
            let (p, f) =
                (r.split_once(": ")).ok_or_else(|| format!("`{l}` is no interface line"))?;
            let i = n.param(p)?;
            let f = match f.strip_suffix(" and its shape") {
                Some(f) => {
                    s.moves.insert(i);
                    f
                }
                None => f,
            };
            s.writes.insert(i, footprint(n, f)?);
        } else if let Some(r) = l.strip_prefix(STORES_IN) {
            let (p, from) =
                (r.split_once(": ")).ok_or_else(|| format!("`{l}` is no interface line"))?;
            let i = n.param(p)?;
            match from {
                EVERYTHING => s.gains.remove(&i),
                from => s.gains.insert(i, n.params(from)?),
            };
        } else if let Some(r) = l.strip_prefix(HOLDS_BORROW) {
            s.returned = match r {
                NOTHING_HELD => BTreeSet::new(),
                r => n.params(r)?,
            };
        } else if let Some(r) = l.strip_prefix(DESTROYS_VALUES) {
            s.destroys = split_list(r).into_iter().map(str::to_string).collect();
        } else if let Some(r) = l.strip_prefix("stores ") {
            let (t, rs) = (r.split_once(" in regions "))
                .ok_or_else(|| format!("`{l}` is no interface line"))?;
            let rs = split_list(rs).into_iter().map(str::to_string).collect();
            s.stores.insert(t.to_string(), rs);
        } else if let Some(r) = l.strip_prefix("callback ") {
            let (p, rest) = r.split_once(": envelope ").ok_or("no envelope")?;
            let i = n.param(p)?;
            let mut parts = rest.split("; ");
            let mut cb = CallbackSummary {
                env: edges(
                    (parts.next().unwrap_or_default().strip_prefix("edges "))
                        .ok_or("no envelope `edges {…}`")?,
                )?,
                given: BTreeSet::new(),
                pinned: Vec::new(),
                holds: BTreeSet::new(),
                handed: false,
                handed_of: BTreeSet::new(),
                locked: false,
                aborts_held: Fact::new(),
                tasks: BTreeSet::new(),
                task_local: false,
                cleanup_on: BTreeSet::new(),
                in_cleanup: false,
                quiet: BTreeSet::new(),
                given_puts: BTreeSet::new(),
            };
            let own = Names {
                caps: fn_caps(n.params.get(i)),
                params: n.params,
            };
            for part in parts {
                if let Some(to) = part.strip_prefix(ifacetext::GIVEN) {
                    for x in split_list(to) {
                        let (k, j) = x.split_once(" as ").ok_or("no capability of its own")?;
                        let k = match k {
                            ifacetext::MADE => None,
                            k => Some(n.cap(k)?),
                        };
                        cb.given.insert((own.cap(j)?, k));
                    }
                } else if let Some(r) = part.strip_prefix(ifacetext::GIVEN_PUTS) {
                    cb.given_puts = storage_list(r);
                } else if let Some(f) = part.strip_prefix("pinned: ") {
                    let why = "what its committed interface says it holds".to_string();
                    let at = n.params.get(i).map_or_default(|p| p.span);
                    cb.pinned = vec![(at, why, fact(n, f)?)];
                } else if let Some(ps) = part.strip_prefix("holds ") {
                    cb.holds = n.params(ps)?;
                } else if part == ifacetext::HANDED {
                    cb.handed = true;
                } else if let Some(ts) = part.strip_prefix(ifacetext::HANDED_OF) {
                    cb.handed_of = split_list(ts).into_iter().map(str::to_string).collect();
                } else if part == ifacetext::LOCKED {
                    cb.locked = true;
                } else if let Some(f) = part.strip_prefix(ifacetext::ABORTS_HELD) {
                    cb.aborts_held = fact(n, f)?;
                } else if let Some(cs) = part.strip_prefix(ifacetext::TASKS) {
                    cb.tasks = n.caps(cs)?;
                } else if part == ifacetext::TASK_LOCAL {
                    cb.task_local = true;
                } else if let Some(on) = part.strip_prefix(ifacetext::CLEANUP_ON) {
                    for x in split_list(on) {
                        let (k, j) = x.split_once(" as ").ok_or("no capability of its own")?;
                        cb.cleanup_on.insert((own.cap(j)?, n.cap(k)?));
                    }
                } else if part == ifacetext::IN_CLEANUP {
                    cb.in_cleanup = true;
                } else if let Some(cs) = part.strip_prefix(ifacetext::QUIET) {
                    cb.quiet = own.caps(cs)?;
                } else {
                    return Err(format!("`{part}` is no callback fact"));
                }
            }
            if callbacks.get(i).copied() != Some(false) {
                return Err(format!("a second `callback` line for `{p}`"));
            }
            callbacks[i] = true;
            s.callbacks[i] = Some(cb);
        } else if let Some(r) = l.strip_prefix("result borrows the state of ") {
            s.borrows_caps = n.caps(r)?;
        } else if let Some(r) = l.strip_prefix("result holds the instance of ") {
            s.holds_caps = n.caps(r)?;
        } else if let Some(r) = l.strip_prefix("hands to ") {
            let edges = r.split_once(" code taking the edges of ");
            let (to, who) = match (edges, r.split_once(" callback ")) {
                (Some((to, x)), _) => {
                    let (x, by) = cap_op(n, x)?;
                    (to, Taker::Cap(x, by.to_string()))
                }
                (None, Some((to, g))) => {
                    n.param(g)?;
                    (to, Taker::Callback(g.to_string()))
                }
                (None, None) => return Err(format!("`{l}` is no interface line")),
            };
            let (u, op) = cap_op(n, to)?;
            s.kept.insert((who, u, op.to_string()));
        } else if let Some(r) = l.strip_prefix("cleanup on an abort suspends on ") {
            s.cleanup_on = n.caps(r)?;
        } else if let Some(r) = l.strip_prefix("reads regions ") {
            s.gets = split_list(r).into_iter().map(str::to_string).collect();
        } else if let Some(r) = l.strip_prefix("writes regions ") {
            s.puts = storage_list(r);
        } else if let Some((of, r)) = (l.strip_prefix(ifacetext::LOAN))
            .map(|r| (LoanOf::Lent, r))
            .or_else(|| Some((LoanOf::Receiver, l.strip_prefix(ifacetext::RECEIVER)?)))
        {
            let loan = |c: &str| match c.strip_suffix(ifacetext::EXCLUSIVE) {
                Some(c) => (c.to_string(), Hold::new(of, true)),
                None => (c.to_string(), Hold::new(of, false)),
            };
            if let Some((a, b)) = r.split_once(" where ") {
                let b = b
                    .strip_suffix(" is entered")
                    .ok_or("no entered capability")?;
                let (a, h) = loan(a);
                s.loans.caps.insert((n.cap(&a)?, n.cap(b)?, h));
            } else if let Some((a, b)) = r.split_once(ifacetext::OVER) {
                let (a, h) = loan(a);
                let pair = (n.cap(&a)?, n.cap(b)?, h.at_backing());
                s.loans.caps.insert(pair);
            } else if let Some((a, site)) = r.split_once(" across ") {
                let (a, mut h) = loan(a);
                let site = match site.strip_prefix("the backing of ") {
                    Some(x) => {
                        h = h.at_backing();
                        LoanSite::Backing(n.params[n.param(x)?].name.clone())
                    }
                    None => {
                        let g = site.strip_prefix("calls of ").ok_or("no loan site")?;
                        LoanSite::Callback(n.params[n.param(g)?].name.clone())
                    }
                };
                s.loans.calls.insert((n.cap(&a)?, site, h));
            } else {
                return Err(format!("`{l}` is no interface line"));
            }
        } else {
            return Err(format!("`{l}` is no interface line"));
        }
        Ok(())
    }
}

/// `a ⊑ b` (R-Interface): `b` is what callers may assume of a function whose body has `a`,
/// component by component, each in the order in which joining two paths' summaries moves it
/// (a fact holds where more causes do, `always` above every one; a set or footprint grows; a
/// callback's envelope shrinks; `may diverge` is above its absence, ambient atoms grow);
/// the bounds, which the signature fixes, are equal, but that `b` may ask for a `Panic` that
/// halts where `a` does not. What holds of `a` by an unwinding `Panic` then holds of no call.
pub(in crate::check) fn below(a: &Declared, b: &Declared) -> bool {
    let InstSummary {
        callbacks,
        migrates,
        aborts,
        pauses,
        holds_params,
        enters_backings,
        borrows_caps,
        holds_caps,
        kept,
        cleanup_on,
        gets,
        puts,
        sched,
        holds_loans,
        holds_tokens,
        holds_frames,
        holds_aborts,
        beside_tasks,
        loans: Loans {
            caps: loan_caps,
            calls: loan_calls,
        },
        // The signature fixes them: `a.bounds` (the lines) compare them.
        bounds: _,
        why: _,
        handler: _,
        writes,
        moves,
        gains,
        // No interface says it.
        unstored: _,
        returned,
        // A function has none.
        within: _,
        destroys,
        stores,
        // A function's is empty (`InstSummary::destroy_pools`).
        destroy_pools: _,
    } = &a.summary;
    let y = &b.summary;
    let halts = halts();
    let halted =
        |c: &Cause| matches!(c, Cause::Cap(i, n) if b.halts.get(i) == Some(&true) && *n == halts);
    let fact = |f: &Fact, g: &Fact| {
        g.contains(&Cause::Fixed) || f.iter().all(|c| g.contains(c) || halted(c))
    };
    let facts = |f: &BTreeMap<usize, Fact>, g: &BTreeMap<usize, Fact>| {
        (f.iter()).all(|(k, f)| match g.get(k) {
            Some(g) => fact(f, g),
            None => f.iter().all(halted),
        })
    };
    let pins = |c: &CallbackSummary| -> Fact {
        (c.pinned.iter())
            .flat_map(|(_, _, f)| f.iter().cloned())
            .collect()
    };
    let callback = |c: &CallbackSummary, d: &CallbackSummary| {
        let CallbackSummary {
            env,
            given,
            pinned: _,
            holds,
            handed,
            handed_of,
            locked,
            aborts_held,
            tasks,
            task_local,
            cleanup_on,
            in_cleanup,
            quiet,
            given_puts,
        } = c;
        d.env.subset(*env)
            && given.is_subset(&d.given)
            && fact(&pins(c), &pins(d))
            && holds.is_subset(&d.holds)
            && (!handed || d.handed)
            && handed_of.is_subset(&d.handed_of)
            && (!locked || d.locked)
            && fact(aborts_held, &d.aborts_held)
            && tasks.is_subset(&d.tasks)
            && (!task_local || d.task_local)
            && cleanup_on.is_subset(&d.cleanup_on)
            && (!in_cleanup || d.in_cleanup)
            && quiet.is_subset(&d.quiet)
            && given_puts.is_subset(&d.given_puts)
    };
    let callbacks = (callbacks.iter().zip(&y.callbacks)).all(|(c, d)| match (c, d) {
        (Some(c), Some(d)) => callback(c, d),
        (None, None) => true,
        _ => false,
    });
    let foot = |f: &Footprint, g: &Footprint| match (f, g) {
        (_, Footprint::All) => true,
        (Footprint::All, _) => false,
        (Footprint::Paths(ps), Footprint::Paths(qs)) => {
            // A path covers those it prefixes; the whole element storage, each slot of it.
            let covers = |p: &[Step], q: &[Step]| match (p.split_last(), q.split_last()) {
                (Some((Step::Slot(..), pre)), Some((Step::Elems, qre))) => pre == qre,
                _ => p.starts_with(q),
            };
            (ps.iter()).all(|p| qs.iter().any(|q| covers(p, q)))
        }
    };
    let writes = (writes.iter()).all(|(k, f)| y.writes.get(k).is_some_and(|g| foot(f, g)));
    // A parameter absent may come to hold anything.
    let gains = (y.gains.iter()).all(|(k, from)| gains.get(k).is_some_and(|f| f.is_subset(from)));
    // A loan of a kind is covered by one of its kind that conflicts in every mode.
    let any_mode = |h: &Hold| Hold::new(h.of, true);
    let loan_caps = (loan_caps.iter()).all(|&(p, q, h)| {
        y.loans.caps.contains(&(p, q, h)) || y.loans.caps.contains(&(p, q, any_mode(&h)))
    });
    let loan_calls = (loan_calls.iter()).all(|(p, g, h)| {
        y.loans.calls.contains(&(*p, g.clone(), *h))
            || y.loans.calls.contains(&(*p, g.clone(), any_mode(h)))
    });
    let stores = (stores.iter()).all(|(t, rs)| y.stores.get(t).is_some_and(|ss| rs.is_subset(ss)));
    // A bound line per capability parameter, in order, as the signature has it.
    let signed = |d: &Declared| -> Vec<String> {
        (d.bounds.iter().enumerate())
            .map(|(i, l)| match d.halts.contains_key(&i) {
                true => l.replacen(HALTS, "", 1),
                false => l.clone(),
            })
            .collect()
    };
    signed(a) == signed(b)
        && (a.halts.iter()).all(|(i, halt)| !halt || b.halts.get(i) == Some(&true))
        && a.ambient.is_subset(&b.ambient)
        && fact(migrates, &y.migrates)
        && fact(sched, &y.sched)
        && facts(aborts, &y.aborts)
        && (pauses.iter()).all(|(i, f)| y.pauses.get(i).is_some_and(|g| f.is_subset(g)))
        && facts(holds_params, &y.holds_params)
        && enters_backings.is_subset(&y.enters_backings)
        && facts(holds_loans, &y.holds_loans)
        && facts(holds_tokens, &y.holds_tokens)
        && facts(holds_frames, &y.holds_frames)
        && facts(holds_aborts, &y.holds_aborts)
        && (beside_tasks.iter())
            .all(|(i, by)| y.beside_tasks.get(i).is_some_and(|z| by.is_subset(z)))
        && callbacks
        && borrows_caps.is_subset(&y.borrows_caps)
        && holds_caps.is_subset(&y.holds_caps)
        && kept.is_subset(&y.kept)
        && cleanup_on.is_subset(&y.cleanup_on)
        && gets.is_subset(&y.gets)
        && puts.is_subset(&y.puts)
        && writes
        && moves.is_subset(&y.moves)
        && gains
        && returned.is_subset(&y.returned)
        && loan_caps
        && loan_calls
        && destroys.is_subset(&y.destroys)
        && stores
}

impl Checker<'_> {
    /// The interface header function `name` prints (`weir interface`), if it has one.
    fn fn_header_of(&self, name: &str) -> Option<String> {
        (self.idx.fn_decl(name)).map(|f| sigtext::fn_header(f, &self.idx))
    }

    /// Function `name`'s interface `lines` read back over its signature (`read_interface`).
    fn read_interface_of(&self, name: &str, lines: &[&str]) -> Result<Declared, Unread> {
        let f = (self.idx.fn_decl(name)).ok_or((0, format!("no function `{name}`")))?;
        self.read_interface(f, lines)
    }
}

/// Reads committed interface text against a program (R-Interface): `weir interface --check`
/// and the packages' check compare a function's interface with its committed entry in the
/// order `below` defines.
pub struct InterfaceReader<'p> {
    c: Checker<'p>,
}

impl<'p> InterfaceReader<'p> {
    pub fn new(prog: &'p Program) -> Self {
        InterfaceReader {
            c: Checker::new(Index::new(prog), None, None),
        }
    }

    /// The interface header function `name` prints (`weir interface`), if it has one.
    pub fn header(&self, name: &str) -> Option<String> {
        self.c.fn_header_of(name)
    }

    /// Whether committed `lines` of function `name` read back over its signature: the line
    /// that does not, by index, and why.
    pub fn read(&self, name: &str, lines: &[&str]) -> Result<(), (usize, String)> {
        self.c.read_interface_of(name, lines).map(|_| ())
    }

    /// How function `name`'s interface `lines` compare with its `committed` lines: `Err` names
    /// a committed line that does not read back (`read`).
    pub fn order(
        &self,
        name: &str,
        lines: &[&str],
        committed: &[&str],
    ) -> Result<Order, (usize, String)> {
        let b = self.c.read_interface_of(name, committed)?;
        let a = (self.c.read_interface_of(name, lines))
            .unwrap_or_else(|(i, e)| panic!("an interface weir printed reads back: line {i}: {e}"));
        Ok(match (below(&a, &b), below(&b, &a)) {
            (true, true) => Order::Same,
            (true, false) => Order::Narrower,
            (false, _) => Order::Wider,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A committed line that does not read back over the function's signature is an error
    /// naming it, and so is a function the program does not declare (`InterfaceReader::read`).
    #[test]
    fn a_line_that_does_not_read_back_is_an_error() {
        let src = "pub fn f() -> Int { 1 }\nfn main() -> Int { f() }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let r = InterfaceReader::new(&prog);
        assert!(r.read("f", &["no such line"]).is_err());
        assert!(r.read("g", &[]).is_err());
    }

    /// The shortcut a header takes is sound for std (decision 2442): every consumer reads a std
    /// `pub fn`'s committed `.iface` entry instead of its body (surface.md §11), so for each one the
    /// declaration the reader makes of the entry must be what checking the body publishes, value
    /// for value, as an interface states it (`stated`): the summary (`InstSummary`'s equality,
    /// every component but the constraints' provenance), the ambient atoms and the bound lines. A
    /// summary component the printer or the reader leaves out reads back at its bottom and fails
    /// here for any std function that has it. Over the std modules whose index in `FILES`' modules
    /// is `slice` modulo `STD_SLICES`, so the slices' tests share the work.
    fn std_entries_read_back(slice: usize) {
        let lib = crate::surface::LoadOptions {
            headers: false,
            library: true,
            imports: false,
            std: crate::surface::StdLoad::Reached,
            partial: crate::surface::Partial::Dropped,
            blessing: false,
        };
        let modules = (crate::stdlib::FILES.iter()).filter(|(p, _)| p.ends_with(".weir"));
        let (mut read, mut committed) = (0, 0);
        for (path, src) in modules.skip(slice).step_by(STD_SLICES) {
            let iface = path.replace(".weir", ".iface");
            committed += (crate::stdlib::FILES.iter())
                .find(|(p, _)| *p == iface)
                .map_or(0, |(_, text)| ifacetext::entries(text).len());
            let path = format!("{}/{path}", crate::stdlib::ROOT);
            let an = crate::Analysis::load(&path, src, &crate::surface::NoFiles, lib);
            let (Ok(prog), Ok(report)) = (an.program(), an.report()) else {
                panic!("{path} does not elaborate");
            };
            assert!(report.diags.is_empty(), "{path} is rejected");
            let c = Checker::new(Index::new(prog), None, None);
            for (name, entry) in &prog.interfaces.entries {
                let f = c.idx.fn_decl(name).expect("an entry's function");
                if f.span.file != FileId::ENTRY {
                    continue;
                }
                let lines: Vec<&str> = entry.lines.iter().map(String::as_str).collect();
                let got = (c.read_interface(f, &lines)).unwrap_or_else(|(i, e)| {
                    panic!("`{name}`'s entry line {i} does not read: {e}")
                });
                let unit = UnitName::Fn(name.clone());
                let body = (report.summaries.iter())
                    .find_map(|(u, s)| (*u == unit).then_some(&s.0.summary))
                    .unwrap_or_else(|| panic!("`{name}`'s body was not checked"));
                let mut want = stated(body);
                (want.gains, want.returned) = read_stores(c.told_stores(f, body));
                assert_eq!(stated(&got.summary), want, "`{name}`'s summary");
                assert_eq!(
                    got.ambient,
                    *c.idx.body_reach(Unit::Fn(name)).ambient,
                    "`{name}`'s ambient atoms"
                );
                let item = (report.interfaces(prog).iter())
                    .find(|i| i.item == ifacetext::InterfaceItem::Fn(name.clone()))
                    .expect("a checked function's interface");
                let bounds: Vec<&str> = (item.lines.iter())
                    .filter(|l| l.part == ifacetext::Part::Bound)
                    .map(|l| l.text.as_str())
                    .collect();
                assert_eq!(got.bounds, bounds, "`{name}`'s bounds");
                read += 1;
            }
        }
        assert_eq!(read, committed, "every committed std entry is read");
    }

    /// How many tests `std_entries_read_back` is split over.
    const STD_SLICES: usize = 4;

    #[test]
    fn std_entries_read_back_as_their_bodies_publish_0() {
        std_entries_read_back(0);
    }

    #[test]
    fn std_entries_read_back_as_their_bodies_publish_1() {
        std_entries_read_back(1);
    }

    #[test]
    fn std_entries_read_back_as_their_bodies_publish_2() {
        std_entries_read_back(2);
    }

    #[test]
    fn std_entries_read_back_as_their_bodies_publish_3() {
        std_entries_read_back(3);
    }

    /// Summary `s` as an interface states it (decision 2442), by the two normalisations the
    /// printer makes on purpose: a fact with a cause no bound narrows (`Fixed`) holds always and is
    /// that cause alone, as an `aborts` fact naming no op is (`c.*`); and a callback's pins are one
    /// fact, their provenance (where and why each arose) the body's own diagnostics'. Every other
    /// component is kept as it is, so one the reader does not fill differs.
    fn stated(s: &InstSummary) -> InstSummary {
        let always = |f: &Fact| match f.contains(&Cause::Fixed) {
            true => fixed(),
            false => f.clone(),
        };
        let each = |m: &BTreeMap<usize, Fact>| -> BTreeMap<usize, Fact> {
            m.iter().map(|(k, f)| (*k, always(f))).collect()
        };
        let InstSummary {
            callbacks,
            migrates,
            aborts,
            pauses,
            holds_params,
            enters_backings,
            borrows_caps,
            holds_caps,
            kept,
            cleanup_on,
            gets,
            puts,
            sched,
            holds_loans,
            holds_tokens,
            holds_frames,
            holds_aborts,
            beside_tasks,
            loans,
            bounds,
            why,
            handler,
            writes,
            moves,
            gains,
            unstored: _,
            returned,
            within: _,
            destroys,
            stores,
            destroy_pools,
        } = s.clone();
        let callback = |cb: CallbackSummary| {
            let CallbackSummary {
                env,
                given,
                pinned,
                holds,
                handed,
                handed_of,
                locked,
                aborts_held,
                tasks,
                task_local,
                cleanup_on,
                in_cleanup,
                quiet,
                given_puts,
            } = cb;
            let joined: Fact = (pinned.iter())
                .flat_map(|(_, _, f)| f.iter().cloned())
                .collect();
            CallbackSummary {
                env,
                given,
                pinned: match joined.is_empty() {
                    true => Vec::new(),
                    false => vec![(Span::default(), String::new(), always(&joined))],
                },
                holds,
                handed,
                handed_of,
                locked,
                aborts_held: always(&aborts_held),
                tasks,
                task_local,
                cleanup_on,
                in_cleanup,
                quiet,
                given_puts,
            }
        };
        InstSummary {
            callbacks: callbacks.into_iter().map(|c| c.map(callback)).collect(),
            migrates: always(&migrates),
            aborts: (aborts.into_iter())
                .map(|(i, f)| match s.abort_ops(i) {
                    Some(_) => (i, f),
                    None => (i, fixed()),
                })
                .collect(),
            pauses,
            holds_params: each(&holds_params),
            enters_backings,
            borrows_caps,
            holds_caps,
            kept,
            cleanup_on,
            gets,
            puts,
            sched: always(&sched),
            holds_loans: each(&holds_loans),
            holds_tokens: each(&holds_tokens),
            holds_frames: each(&holds_frames),
            holds_aborts: each(&holds_aborts),
            beside_tasks,
            loans,
            bounds,
            why,
            handler,
            writes,
            moves,
            gains,
            unstored: BTreeSet::new(),
            returned,
            within: BTreeSet::new(),
            destroys,
            stores,
            destroy_pools,
        }
    }
}
