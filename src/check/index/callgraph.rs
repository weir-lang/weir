//! The divergence call graph (`call_graph`) and what it decides of each unit: its reach
//! (`Reach`: ambient effects, recursion, divergence) and the cycles it lies on.

use super::*;
use std::sync::Arc;

#[cfg(test)]
thread_local! {
    /// How many divergence call graphs this thread built (`Index::divergence`).
    pub(in crate::check) static DIVERGENCES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<'p> Index<'p> {
    fn divergence(&self) -> &Divergence {
        self.shared_divergence()
    }
    /// The divergence call graph's decisions, made now if no query has: what another index of
    /// the same program starts from (`Index::with_parts`), as a check's worker threads' do.
    pub(in crate::check) fn shared_divergence(&self) -> &Arc<Divergence> {
        self.divergence.get_or_init(|| {
            #[cfg(test)]
            DIVERGENCES.with(|n| n.set(n.get() + 1));
            Arc::new(call_graph(&self.decls).divergence)
        })
    }
    /// The divergence call graph's decisions if a query has made them: what a later index of
    /// the same program may start from (`Index::with_parts`).
    pub(in crate::check) fn computed_divergence(&self) -> Option<Arc<Divergence>> {
        self.divergence.get().cloned()
    }
    /// What a call of code unit `u` may do by the divergence call graph: a declared function's
    /// committed entry says (R-Interface), any other unit's body.
    pub(in crate::check) fn reach(&self, u: Unit<'_>) -> Reach {
        let d = self.divergence();
        Reach {
            ambient: d.ambient.get(u).cloned().unwrap_or_default(),
            recursive: d.recursive.get(u).is_some(),
        }
    }
    /// What code unit `u`'s body may do, reading declared callees' entries.
    pub(in crate::check) fn body_reach(&self, u: Unit<'_>) -> Reach {
        let d = self.divergence();
        Reach {
            ambient: d.body_ambient.get(u).cloned().unwrap_or_default(),
            recursive: d.recursive.get(u).is_some(),
        }
    }
    /// Whether `a` and `b` lie on one cycle of the frame graph: the divergence call graph
    /// without the calls inside closures a `held` op parameter receives, whose tasks take their
    /// frames from a table (R-FrameAlloc).
    pub(in crate::check) fn same_cycle(&self, a: Unit<'_>, b: Unit<'_>) -> bool {
        let cycles = &self.divergence().frame_cycles;
        let cycle = |u| cycles.get(u).copied();
        cycle(a).is_some_and(|c| cycle(b) == Some(c))
    }
    /// The divergence call graph's edges: each code unit with the units it may run.
    pub(in crate::check) fn calls(&self) -> Vec<(Unit<'p>, Vec<Unit<'p>>)> {
        call_graph(&self.decls).calls
    }
    /// Every call of function or extern `callee` in the program's bodies, closures included,
    /// as the divergence call graph counts them.
    pub fn call_sites(&self, callee: &str) -> Vec<Span> {
        let mut out = Vec::new();
        if self.callee(callee).is_none() {
            return out;
        }
        for (_, _, bodies) in unit_bodies(self.program()) {
            for (_, b) in bodies {
                walk_block(b, &mut |e| {
                    if matches!(&e.kind, ExprKind::Call { callee: c, .. } if c == callee) {
                        out.push(e.span);
                    }
                });
            }
        }
        out
    }
}

/// Something of each of some code units, by kind and name: an item's id is not a unit's, since the
/// handlers that closures become have that of the code they are written in.
#[derive(Debug, PartialEq)]
struct ByUnit<T>([HashMap<Box<str>, T>; 5]);

impl<T> ByUnit<T> {
    fn place(u: Unit<'_>) -> (usize, &str) {
        match u {
            Unit::Fn(n) => (0, n),
            Unit::Extern(n) => (1, n),
            Unit::Handler(n) => (2, n),
            Unit::Drop(n) => (3, n),
            Unit::Const(n) => (4, n),
        }
    }
    fn get(&self, u: Unit<'_>) -> Option<&T> {
        let (kind, name) = Self::place(u);
        self.0[kind].get(name)
    }
}

/// Of a unit declared twice, the first's (W-Name reports it).
impl<'u, T> FromIterator<(Unit<'u>, T)> for ByUnit<T> {
    fn from_iter<I: IntoIterator<Item = (Unit<'u>, T)>>(all: I) -> ByUnit<T> {
        let mut out = ByUnit(std::array::from_fn(|_| HashMap::new()));
        for (u, t) in all {
            let (kind, name) = Self::place(u);
            out.0[kind].entry(name.into()).or_insert(t);
        }
        out
    }
}

/// What the divergence call graph (`call_graph`) decides, by unit.
#[derive(Debug, PartialEq)]
pub(in crate::check) struct Divergence {
    /// What callers read: the ambient atoms of units that reach one (`Reach::ambient`), a
    /// declared function's by its committed entry.
    ambient: ByUnit<Arc<BTreeSet<String>>>,
    /// What each body runs, with each declared callee's committed ambient atoms.
    body_ambient: ByUnit<Arc<BTreeSet<String>>>,
    /// The component of each unit on a cycle of the frame graph (R-FrameAlloc).
    frame_cycles: ByUnit<usize>,
    /// Handlers with a clause of a `terminates` op on a cycle that need not end (R-Canon
    /// clause 9), and other units on such a cycle.
    recursive: ByUnit<()>,
}

/// What the divergence call graph decides about one code unit: the atoms it may perform with
/// no capability, `diverge` among them (R-NoAmbient).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::check) struct Reach {
    /// The ambient atoms: `diverge` if the unit may loop or run itself again, `foreign` if it
    /// may run an extern with no declared row, the declared row atoms of each extern with one
    /// it may run, and `Alloc` if it may run `task`.
    pub(in crate::check) ambient: Arc<BTreeSet<String>>,
    /// A `terminates` op's clause of the unit lies on a cycle that need not end: it may run
    /// itself again (R-Canon clauses 6, 9).
    pub(in crate::check) recursive: bool,
}

impl Reach {
    /// What running both may do.
    pub(in crate::check) fn join(mut self, o: Reach) -> Reach {
        if !o.ambient.is_subset(&self.ambient) {
            Arc::make_mut(&mut self.ambient).extend(o.ambient.iter().cloned());
        }
        self.recursive |= o.recursive;
        self
    }
    pub(in crate::check) fn diverges(&self) -> bool {
        self.ambient.contains(DIVERGE)
    }
}

/// The divergence call graph: what it decides, and its edges.
struct CallGraph<'p> {
    divergence: Divergence,
    calls: Vec<(Unit<'p>, Vec<Unit<'p>>)>,
}

/// What a code unit's body destroys by its type (`call_graph`): values, whose drop glue runs,
/// and values under a canonical guard, whose canonical consumer runs.
#[derive(Clone, Copy, Default)]
struct ByType {
    glue: bool,
    consumers: bool,
}

impl ByType {
    fn join(&mut self, o: ByType) {
        self.glue |= o.glue;
        self.consumers |= o.consumers;
    }
}

/// Whether `tparams` declares a type parameter (not only regions).
fn has_types(tparams: &[TypeParam]) -> bool {
    TypeParam::types(tparams).next().is_some()
}

/// Each code unit with the item declaring it and the bodies it runs, each with the parameters
/// it binds: a function's or extern's body, a handler's clauses and `finally`, a struct's drop
/// glue.
type UnitBody<'p> = (Unit<'p>, ItemId, Vec<(&'p [Param], &'p Block)>);

pub(in crate::check) fn unit_bodies(prog: &Program) -> impl Iterator<Item = UnitBody<'_>> {
    let fns = (prog.fns.iter()).map(|f| {
        (
            Unit::Fn(&f.name),
            f.span.item,
            vec![(&f.params[..], &f.body)],
        )
    });
    let externs = (prog.externs.iter()).map(|x| {
        (
            Unit::Extern(&x.name),
            x.span.item,
            x.body.iter().map(|b| (&x.params[..], b)).collect(),
        )
    });
    let handlers = prog.handlers.iter().chain(&prog.canon_bounds).map(|h| {
        let clauses = h.clauses.iter().map(|c| (&c.params[..], &c.body));
        let bodies = clauses.chain(h.finally.as_ref().map(|f| (&[][..], f)));
        (Unit::Handler(&h.name), h.span.item, bodies.collect())
    });
    let drops = (prog.structs.iter()).filter_map(|s| {
        let body = &s.drop.as_ref()?.body;
        Some((Unit::Drop(&s.name), s.span.item, vec![(&[][..], body)]))
    });
    let consts =
        (prog.consts.iter()).map(|c| (Unit::Const(&c.name), c.span.item, vec![(&[][..], &c.body)]));
    fns.chain(externs)
        .chain(handlers)
        .chain(drops)
        .chain(consts)
}

/// Whether built-in `b` may destroy a value by its type: `destroy_raw` the one its pointer
/// holds, an aborting allocation its operand (R-Edge clause 11).
fn builtin_destroys(b: Builtin) -> bool {
    matches!(
        b,
        Builtin::Raw(RawOp::DestroyRaw) | Builtin::Rc(_) | Builtin::Gen(GenOp::New)
    )
}

/// Code units that may perform `diverge` (they loop, call a `dyn` box, lie on a call-graph
/// cycle, or reach one that does), and those on a cycle by component. A `destroy`,
/// `destroy_raw`, an allocation
/// (whose abort destroys its operand), a reflected literal (whose abort or exit destroys the
/// fields it evaluated) and canonical guards
/// dispatch by type: a unit that destroys reaches the drop glue (a canonical guard, the
/// canonical consumer) of every struct its item names, transitively (`ConstGraph::structs`), the
/// types its values may have; drop glue, which runs for `self`, its own struct only through what
/// that names (`structs_within`). A value of a type parameter is the instantiating code's: a call of
/// a generic unit that destroys one destroys there too (`destroys`).
fn call_graph<'p>(idx: &Decls<'p>) -> CallGraph<'p> {
    let prog = idx.program();
    // Closure literals that a `held` op parameter receives (R-Held): a task that runs there takes
    // its frame from the table, so the calls in it are not edges of the frame graph (decision
    // 388). A perform's capability resolves to its binder in scope (`walk_scoped`): a `with` or
    // `with canon`, a closure's capability parameter, else the unit's own. A literal is excluded
    // only if that effect declares the op with that parameter `held`; an unresolved name excludes
    // nothing.
    let held_at = |effect: &str, op: &str, i: usize| {
        idx.effect_decl(effect).is_some_and(|e| {
            e.ops
                .iter()
                .any(|o| o.name == op && o.params.get(i).is_some_and(|p| p.held))
        })
    };
    let mut units: Vec<Unit<'p>> = Vec::new();
    let mut items: Vec<ItemId> = Vec::new();
    let mut succ: Vec<Vec<Unit<'p>>> = Vec::new();
    let mut frame_succ: Vec<Vec<Unit<'p>>> = Vec::new();
    // Units that perform `diverge` themselves: a `loop`, or a call of a `dyn` box, which may
    // reach itself through a store with no call-graph cycle (R-Dyn clause 8).
    let mut diverging: Vec<bool> = Vec::new();
    // What each does that no clause runs: the installation of a CPU feature's handler, which halts
    // where the CPU lacks it, and a `par` (R-GroundCharge clause 1).
    let mut charged: Vec<Ground> = Vec::new();
    // What each body destroys by type: in all of it, and outside `held` closures.
    let mut by_type: Vec<ByType> = Vec::new();
    // Handlers whose clauses or `finally` resume: what they destroy may be a value of the
    // answer type `R`, a type parameter each `with` instantiates (R-Clause clause 7).
    let mut resumes: Vec<bool> = Vec::new();
    let mut frame_by_type: Vec<ByType> = Vec::new();
    for (unit, item, bodies) in unit_bodies(prog) {
        let blocks: Vec<&Block> = bodies.iter().map(|(_, b)| *b).collect();
        let decl: &[CapParam] = match unit {
            Unit::Fn(n) => idx.fn_decl(n).map_or(&[], |f| &f.caps),
            Unit::Handler(n) => idx.handler(n).map_or(&[], |h| &h.caps),
            Unit::Const(n) => idx.const_decl(n).map_or(&[], |c| &c.caps),
            Unit::Extern(_) | Unit::Drop(_) => &[],
        };
        let effect_of = |scope: &walk::Binders<'p>, cap: &str| match walk::binder(scope, cap) {
            Some(Some(by)) => match &by.kind {
                // An unknown handler binds the name to no effect, which excludes nothing.
                ExprKind::With { handler, .. } => {
                    idx.handler(handler.as_str()).map(|h| h.effect.as_str())
                }
                ExprKind::WithCanon { effect, .. } => Some(effect.as_str()),
                ExprKind::Closure { caps, .. } => (caps.iter())
                    .find(|c| c.name == cap)
                    .map(|c| c.effect.as_str()),
                _ => None,
            },
            Some(None) => None,
            None => decl
                .iter()
                .find(|c| c.name == cap)
                .map(|c| c.effect.as_str()),
        };
        let mut held_nodes: HashSet<ExprId> = HashSet::new();
        for b in blocks.iter() {
            walk::walk_scoped(b, &mut |e, scope| {
                let ExprKind::Perform { cap, op, args } = &e.kind else {
                    return;
                };
                let Some(effect) = effect_of(scope, cap) else {
                    return;
                };
                for (i, a) in args.iter().enumerate() {
                    if let ExprKind::Closure { body, moves, .. } = &a.kind
                        && held_at(effect, op, i)
                    {
                        let guards = moves.iter().filter_map(|m| match &m.guard {
                            Some(Guard::Block(g)) => Some(g),
                            _ => None,
                        });
                        for b in guards.chain([body]) {
                            walk_block(b, &mut |n| {
                                held_nodes.insert(n.id);
                            });
                        }
                    }
                }
            });
        }
        let mut out = Vec::new();
        let mut frame_out = Vec::new();
        // The trait effects whose `canon` handlers `out` and `frame_out` already list: a
        // repeated `with canon` adds no edge, so N installations of a trait with N declarations
        // list each declaration once, not N times.
        let (mut canon_out, mut canon_frame) = (HashSet::new(), HashSet::new());
        let boxes = dyn_calls(&bodies);
        let mut diverges = false;
        let mut charge = Ground::NONE;
        let mut has_resume = false;
        let (mut destroys, mut frame_destroys) = (ByType::default(), ByType::default());
        for b in blocks {
            walk::walk_scoped(b, &mut |e, _| {
                let before = out.len();
                let mut here = ByType::default();
                match &e.kind {
                    ExprKind::Loop(l, b) => diverges |= walk::comes_round(l.as_deref(), b),
                    ExprKind::Resume(..) => has_resume = true,
                    ExprKind::Call { callee, .. } => {
                        diverges |= boxes.contains(&e.id);
                        if idx.fn_decl(callee).is_some() {
                            out.push(Unit::Fn(callee));
                        } else if idx.extern_decl(callee).is_some() {
                            out.push(Unit::Extern(callee));
                        } else if let Some(b) = Builtin::from_name(callee) {
                            here.glue = builtin_destroys(b);
                        }
                    }
                    ExprKind::With { handler, .. } => {
                        let asks = (idx.handler(handler)).and_then(prelude::Feature::of_handler);
                        if asks.is_some() {
                            charge = charge.with(GroundAtom::Halt);
                        }
                        out.push(Unit::Handler(handler))
                    }
                    ExprKind::Par { .. } => charge = charge.union(prelude::PAR_GROUND),
                    // Which declaration serves the type is known only at instantiation.
                    ExprKind::WithCanon { effect, .. } => {
                        let handlers =
                            (idx.canons_of(effect).iter()).map(|c| Unit::Handler(&c.handler));
                        if canon_out.insert(effect.as_str()) {
                            out.extend(handlers);
                        } else if !held_nodes.contains(&e.id) && canon_frame.insert(effect.as_str())
                        {
                            frame_out.extend(handlers);
                        }
                    }
                    // An aborting allocation destroys its operand, and an abort or exit out of
                    // a reflected literal the fields it evaluated (R-Edge clause 11, W-FieldLoop
                    // clause 5).
                    ExprKind::Destroy { .. }
                    | ExprKind::New { .. }
                    | ExprKind::ReflectLit { .. } => here.glue = true,
                    ExprKind::OnAbort(_, Guard::Canonical(..)) => here.consumers = true,
                    ExprKind::Closure { moves, .. }
                        if (moves.iter())
                            .any(|m| matches!(m.guard, Some(Guard::Canonical(..)))) =>
                    {
                        here.consumers = true
                    }
                    _ => {}
                }
                destroys.join(here);
                if !held_nodes.contains(&e.id) {
                    frame_out.extend_from_slice(&out[before..]);
                    frame_destroys.join(here);
                    if let ExprKind::WithCanon { effect, .. } = &e.kind {
                        canon_frame.insert(effect.as_str());
                    }
                }
            });
        }
        // Which of them a call runs is known only at instantiation (R-Override clause 6).
        if let Unit::Fn(n) = unit {
            let by = || idx.overrides_of(n).map(Unit::Fn);
            out.extend(by());
            frame_out.extend(by());
        }
        // A trait bound's clause ends in `loop {}` only to take its op's type: whether it
        // diverges is what the trait declares, each op `terminates` or not (R-Canon clause 4).
        if let Unit::Handler(n) = unit
            && idx.is_canon_bound(n)
            && let Some(b) = idx.handler(n)
        {
            diverges =
                (idx.effect_decl(&b.effect)).is_none_or(|e| e.ops.iter().any(|o| !o.terminates));
        }
        units.push(unit);
        items.push(item);
        succ.push(out);
        frame_succ.push(frame_out);
        diverging.push(diverges);
        charged.push(charge);
        resumes.push(has_resume);
        by_type.push(destroys);
        frame_by_type.push(frame_destroys);
    }
    // A duplicate declaration keeps its first index (W-Name reports it).
    let mut index: HashMap<Unit<'p>, usize> = HashMap::new();
    for (i, u) in units.iter().enumerate() {
        index.entry(*u).or_insert(i);
    }
    let to_edges = |s: &[Vec<Unit<'p>>]| -> Vec<Vec<usize>> {
        s.iter()
            .map(|s| s.iter().filter_map(|u| index.get(u).copied()).collect())
            .collect()
    };
    // A unit destroys values of its type parameters when it has some and destroys at all: what
    // calls it destroys what it instantiates them with, and a declared function's callers read
    // whether it does from its committed entry (`destroys values of`, R-Interface). A handler
    // that resumes has one more, its answer type, which a `with` instantiates with its body's.
    let generic = |m: usize| match units[m] {
        Unit::Fn(n) => idx.fn_decl(n).is_some_and(|f| has_types(&f.tparams)),
        Unit::Handler(n) => resumes[m] || idx.handler(n).is_some_and(|h| has_types(&h.tparams)),
        Unit::Drop(n) => idx.struct_decl(n).is_some_and(|s| has_types(&s.tparams)),
        Unit::Extern(_) | Unit::Const(_) => false,
    };
    let entry = |m: usize| match units[m] {
        Unit::Fn(n) => prog.interfaces.entries.get(n),
        _ => None,
    };
    let destroys_params =
        |m: usize, d: &[bool]| entry(m).map_or(generic(m) && d[m], IfaceEntry::destroys);
    let calls = to_edges(&succ);
    let mut destroys: Vec<bool> = by_type.iter().map(|b| b.glue).collect();
    let mut callers = vec![Vec::new(); units.len()];
    for (m, es) in calls.iter().enumerate() {
        for &n in es {
            callers[n].push(m);
        }
    }
    let mut work: Vec<usize> = (0..units.len())
        .filter(|&m| destroys_params(m, &destroys))
        .collect();
    while let Some(n) = work.pop() {
        for &m in &callers[n] {
            if !destroys[m] {
                destroys[m] = true;
                if destroys_params(m, &destroys) {
                    work.push(m);
                }
            }
        }
    }
    // What a unit destroys runs the glue (or consumers) of the structs its item names.
    let names = ConstGraph::sharing(prog, idx.canon_table());
    let frame_calls = to_edges(&frame_succ);
    for m in 0..units.len() {
        let all = ByType {
            glue: destroys[m],
            consumers: by_type[m].consumers,
        };
        if !all.glue && !all.consumers {
            continue;
        }
        let frame = ByType {
            glue: frame_by_type[m].glue
                || (frame_calls[m].iter()).any(|&n| destroys_params(n, &destroys)),
            consumers: frame_by_type[m].consumers,
        };
        let mut held: Vec<&'p StructDecl> = match units[m] {
            Unit::Drop(_) => names.structs_within(items[m]),
            _ => names.structs(items[m]),
        };
        held.sort_by(|a, b| a.name.cmp(&b.name));
        let runs = |b: ByType| {
            (held.iter()).flat_map(move |s| {
                let glue = (b.glue && s.drop.is_some()).then(|| Unit::Drop(&s.name));
                let consumer = (s.on_abort.as_deref()).filter(|_| b.consumers);
                glue.into_iter().chain(consumer.map(Unit::Fn))
            })
        };
        succ[m].extend(runs(all));
        frame_succ[m].extend(runs(frame));
    }
    let edges = to_edges(&succ);
    let comps = tarjan(&edges);
    // Components come callees first, so a component's successors are already decided.
    let mut comp_of = vec![0; units.len()];
    for (c, members) in comps.iter().enumerate() {
        for &m in members {
            comp_of[m] = c;
        }
    }
    // An extern runs its declared row's atoms, or with none `foreign` (R-NoAmbient), and so
    // does every unit reaching it: the declared row is a trust assertion that its body does no
    // more, so what that body calls is not followed but for `diverge`, since the body is code
    // too. `diverge` is a `loop`'s or a cycle's that need not end (R-Canon clause 9). A declared
    // function's callers read its committed entry's (R-Interface), so an edge into one takes the
    // entry's; its own body's, on cycles included, must be within it.
    let row_of = |m: usize| match units[m] {
        Unit::Extern(n) => idx.extern_decl(n).map(|x| match &x.row {
            Some(row) => row.iter().cloned().collect(),
            None => BTreeSet::from([FOREIGN.to_string()]),
        }),
        _ => None,
    };
    let declared_ambient: Vec<Option<Arc<BTreeSet<String>>>> = (units.iter())
        .map(|u| match u {
            Unit::Fn(n) => (prog.interfaces.entries.get(*n))
                .map(|e| Arc::new(ifacetext::entry_ambient(&e.lines))),
            _ => None,
        })
        .collect();
    let rec = recursive_units(idx, &units, &index, &edges);
    let mut comp_ambient: Vec<Arc<BTreeSet<String>>> = vec![Arc::default(); comps.len()];
    for (c, members) in comps.iter().enumerate() {
        let cyclic = members.len() > 1 || edges[members[0]].contains(&members[0]);
        let mut atoms = BTreeSet::new();
        for &m in members {
            if (cyclic && rec.unbounded[m]) || diverging[m] {
                atoms.insert(DIVERGE.to_string());
            }
            atoms.extend(charged[m].iter().map(|g| g.name().to_string()));
            let row = row_of(m);
            for &n in edges[m].iter().filter(|&&n| comp_of[n] != c) {
                let d = (declared_ambient[n].as_ref()).unwrap_or(&comp_ambient[comp_of[n]]);
                let followed = d.iter().filter(|a| row.is_none() || *a == DIVERGE);
                atoms.extend(followed.cloned());
            }
            atoms.extend(row.into_iter().flatten());
        }
        comp_ambient[c] = Arc::new(atoms);
    }
    let body_of = |m: usize| {
        let comp = &comp_ambient[comp_of[m]];
        let Some(mut row) = row_of(m) else {
            return comp.clone();
        };
        if comp.contains(DIVERGE) {
            row.insert(DIVERGE.to_string());
        }
        Arc::new(row)
    };
    let nonempty = |(m, a): (usize, Arc<BTreeSet<String>>)| (!a.is_empty()).then(|| (units[m], a));
    let body_ambient = (0..units.len())
        .map(|m| (m, body_of(m)))
        .filter_map(nonempty)
        .collect();
    let ambient = (0..units.len())
        .map(|m| (m, declared_ambient[m].clone().unwrap_or_else(|| body_of(m))))
        .filter_map(nonempty)
        .collect();
    // R-FrameAlloc's cycles: the components of the frame graph, not of the divergence graph.
    let frame_edges = to_edges(&frame_succ);
    CallGraph {
        divergence: Divergence {
            ambient,
            body_ambient,
            frame_cycles: on_cycles(&tarjan(&frame_edges), &frame_edges, &units),
            recursive: rec.recursive,
        },
        // A check reading a handler's recursion reads what its trait capabilities reach too.
        calls: (units.into_iter().zip(succ).zip(rec.caps_succ))
            .map(|((u, mut s), c)| {
                s.extend(c);
                (u, s)
            })
            .collect(),
    }
}

/// Each unit on a cycle of `edges`, with its component among `comps` (`tarjan`'s).
fn on_cycles(comps: &[Vec<usize>], edges: &[Vec<usize>], units: &[Unit<'_>]) -> ByUnit<usize> {
    (comps.iter().enumerate())
        .filter(|(_, members)| members.len() > 1 || edges[members[0]].contains(&members[0]))
        .flat_map(|(c, members)| members.iter().map(move |&m| (units[m], c)))
        .collect()
}

/// What R-Canon clause 9's graph decides (`recursive_units`).
struct Recursion<'p> {
    /// Handlers with a clause of a `terminates` op on a cycle that need not end, and the other
    /// units on one (R-Canon clause 6).
    recursive: ByUnit<()>,
    /// Per unit, whether one of its nodes lies on a cycle that need not end: a unit on a cycle
    /// of the divergence call graph has `diverge` only then (R-NoAmbient clause 1).
    unbounded: Vec<bool>,
    /// Per unit, the handlers its trait-capability edges reach, which a check reading its
    /// recursion reads (`Reuse::reads` walks `CallGraph::calls`).
    caps_succ: Vec<Vec<Unit<'p>>>,
}

/// An edge of R-Canon clause 9's graph: its target node, whether it is *structural* and whether
/// it is *descending*.
type RecEdge = (usize, bool, bool);

/// R-Canon clause 9's graph: the divergence call graph `edges` with a node per clause of each
/// handler (one node for every other unit), whose edges a clause's canonical installations and
/// trait capabilities refine. A capability `h` the clause installs canonically (`with h = canon
/// E`) or takes as a trait capability at a type parameter (installed by resolution, clause 5)
/// runs only the clauses of the ops performed on it, unless `h` is handed on (to a callee, a
/// `with`, a closure's call), which may run any; a written `with` may run any clause of its
/// handler. A trait-capability edge is *structural* when its parameter occurs strictly inside
/// the type the handler serves (`A` in `Less<Pair<A>>`): it runs at a proper part of the
/// installation's type. A perform's edge is *descending* when both ops take a shared borrow
/// first and the argument for it is a strict part of what the clause's own first parameter
/// borrows (`Places`). Every other edge (a call, glue, a written `with`, a capability handed on)
/// is neither. A component all of whose inner edges are structural descends a finite type term;
/// one all of whose inner edges are descending descends the ownership tree of a value a shared
/// borrow freezes. Either ends; a cyclic component that is neither need not. Without `canon`
/// declarations and trait capabilities, every cycle of `edges` is one of this graph through a
/// node of each of its units, and no edge is structural or descending.
fn recursive_units<'p>(
    idx: &Decls<'p>,
    units: &[Unit<'p>],
    index: &HashMap<Unit<'p>, usize>,
    edges: &[Vec<usize>],
) -> Recursion<'p> {
    let clauses = |m: usize| match units[m] {
        Unit::Handler(n) => idx.handler(n).map_or(&[][..], |h| &h.clauses[..]),
        _ => &[][..],
    };
    // Unit `m`'s nodes are `first[m]..first[m + 1]`, one per clause of a handler that has some.
    let mut first = Vec::with_capacity(units.len() + 1);
    let mut n = 0;
    for m in 0..units.len() {
        first.push(n);
        n += clauses(m).len().max(1);
    }
    first.push(n);
    // The nodes of unit `k` an edge running op `op` of it reaches: its clause for `op`, or all.
    let targets = |k: usize, op: Option<&str>| {
        let cs = clauses(k);
        let hit = op.and_then(|o| cs.iter().position(|c| c.op == o));
        match hit {
            Some(i) => first[k] + i..first[k] + i + 1,
            None => first[k]..first[k + 1],
        }
    };
    // Whether op `op` of effect `e` takes a shared borrow first.
    let borrows_first = |e: &str, op: &str| {
        (idx.op(e, op)).is_some_and(|o| {
            (o.params.first()).is_some_and(|p| matches!(p.ty, Ty::Borrow(Mutability::Shared, ..)))
        })
    };
    // The canonical handlers of effect `e`.
    let canon_units = |e: &str| -> Vec<usize> {
        (idx.canons_of(e).iter())
            .filter_map(|c| index.get(&Unit::Handler(&c.handler)).copied())
            .collect()
    };
    // The handlers a `with` may install, any clause of which it may run.
    let written = |e: &Expr| -> Vec<usize> {
        match &e.kind {
            ExprKind::With { handler, .. } => index
                .get(&Unit::Handler(handler))
                .copied()
                .into_iter()
                .collect(),
            ExprKind::WithCanon { effect, .. } => canon_units(effect),
            _ => Vec::new(),
        }
    };
    let mut caps_succ: Vec<Vec<Unit<'p>>> = vec![Vec::new(); units.len()];
    let mut graph: Vec<Vec<RecEdge>> = vec![Vec::new(); n];
    for m in 0..units.len() {
        let cs = clauses(m);
        let h = match units[m] {
            Unit::Handler(n) => idx.handler(n).filter(|_| !cs.is_empty()),
            _ => None,
        };
        let Some(h) = h else {
            graph[first[m]].extend(
                (edges[m].iter()).flat_map(|&k| targets(k, None).map(|t| (t, false, false))),
            );
            continue;
        };
        // What any clause may run: the unit's calls and glue, and what its `finally` installs.
        let mut shared: Vec<usize> = (edges[m].iter().copied())
            .filter(|&k| !matches!(units[k], Unit::Handler(_)))
            .collect();
        if let Some(f) = &h.finally {
            walk_block(f, &mut |e| shared.extend(written(e)));
        }
        // Trait capabilities at a type parameter, each with whether its edges are structural.
        let served = h.effect_args.first().map(|(t, _)| t);
        let mut trait_caps = Vec::new();
        for c in &h.caps {
            let Some((Ty::Param(p), _)) = c.effect_args.first() else {
                continue;
            };
            if !TypeParam::types(&h.tparams).any(|tp| tp.name == *p)
                || !idx.is_trait_effect(&c.effect)
            {
                continue;
            }
            let structural =
                served.is_some_and(|t| !matches!(t, Ty::Param(q) if q == p) && mentions(t, p));
            let ks = canon_units(&c.effect);
            caps_succ[m].extend(ks.iter().map(|&k| units[k]));
            trait_caps.push((c, structural, ks));
        }
        for (i, cl) in cs.iter().enumerate() {
            let out = &mut graph[first[m] + i];
            let places = Places::of(idx, cl, borrows_first(&h.effect, &cl.op));
            let edges_of = |out: &mut Vec<RecEdge>,
                            cap: &str,
                            effect: &str,
                            body: &'p Block,
                            ks: &[usize],
                            s: bool| {
                let (ops, handed) = performs(cap, body, |a| places.descends(a));
                for &k in ks {
                    if handed {
                        out.extend(targets(k, None).map(|t| (t, s, false)));
                    }
                    for &(op, d) in &ops {
                        let d = d && borrows_first(effect, op);
                        out.extend(targets(k, Some(op)).map(|t| (t, s, d)));
                    }
                }
            };
            // A written `with` may run any clause of its handler; a `canon` one, those of the
            // ops performed on it.
            let mut any = shared.clone();
            walk_block(&cl.body, &mut |e| match &e.kind {
                ExprKind::WithCanon {
                    cap, effect, body, ..
                } => edges_of(out, cap, effect, body, &canon_units(effect), false),
                _ => any.extend(written(e)),
            });
            for (c, structural, ks) in &trait_caps {
                edges_of(out, &c.name, &c.effect, &cl.body, ks, *structural);
            }
            out.extend((any.iter()).flat_map(|&k| targets(k, None).map(|t| (t, false, false))));
        }
    }
    let plain: Vec<Vec<usize>> = (graph.iter())
        .map(|es| es.iter().map(|&(t, ..)| t).collect())
        .collect();
    let comps = tarjan(&plain);
    let mut comp_of = vec![0; n];
    for (c, members) in comps.iter().enumerate() {
        for &v in members {
            comp_of[v] = c;
        }
    }
    // A component with an inner edge that is not structural and one that is not descending (or
    // one that is neither) has a closed walk through both and every member.
    let mut unbounded_node = vec![false; n];
    for (c, members) in comps.iter().enumerate() {
        let inner = || {
            (members.iter())
                .flat_map(|&v| &graph[v])
                .filter(|&&(t, ..)| comp_of[t] == c)
        };
        if inner().any(|&(_, s, _)| !s) && inner().any(|&(.., d)| !d) {
            for &v in members {
                unbounded_node[v] = true;
            }
        }
    }
    let mut recursive = Vec::new();
    let mut unbounded = vec![false; units.len()];
    for m in 0..units.len() {
        let cs = clauses(m);
        let effect = match units[m] {
            Unit::Handler(n) => idx.handler(n).and_then(|h| idx.effect_decl(&h.effect)),
            _ => None,
        };
        // A clause counts for clause 6 when its op is `terminates`; any other node always.
        let terminates = |i: usize| {
            cs.get(i).is_none_or(|cl| {
                effect.is_some_and(|e| e.ops.iter().any(|o| o.name == cl.op && o.terminates))
            })
        };
        for (i, v) in (first[m]..first[m + 1]).enumerate() {
            if unbounded_node[v] {
                unbounded[m] = true;
                if terminates(i) {
                    recursive.push((units[m], ()));
                }
            }
        }
    }
    Recursion {
        recursive: recursive.into_iter().collect(),
        unbounded,
        caps_succ,
    }
}

/// The ops performed on capability `cap` in `body`, each with whether `descends` holds of its
/// first argument, and whether `cap` is named otherwise (handed to a callee, a `with` or a
/// closure's call), where any op may run. Where a binder of `body` spelled `cap` is in scope
/// (`walk_scoped`) the name is that binder's, not `cap`.
fn performs<'b>(
    cap: &str,
    body: &'b Block,
    descends: impl Fn(&'b Expr) -> bool,
) -> (Vec<(&'b str, bool)>, bool) {
    let (mut ops, mut handed) = (Vec::new(), false);
    walk::walk_scoped(body, &mut |e, scope| match &e.kind {
        _ if walk::binder(scope, cap).is_some() => {}
        ExprKind::Perform { cap: c, op, args } if c == cap => {
            ops.push((op.as_str(), args.first().is_some_and(&descends)))
        }
        _ => handed |= names_of(e).contains(cap),
    });
    (ops, handed)
}

/// A place under a clause's first parameter `r: &τ` (R-Canon clause 9): whether it is a strict
/// part of `*r`, and its type as far as it is followed.
#[derive(Clone)]
enum PlaceTy<'a> {
    Of(Cow<'a, Ty>),
    /// A variant view (`[v](p)`), usable only as `p.[f]`.
    View,
    /// A field binder's type, or what a by-borrow `match` binder borrows: not followed.
    Opaque,
}

/// The strict parts of what a clause's first parameter borrows, when its op declares it `&τ`:
/// a field (`r.f`, `(*r).f`), a reflected field (`r.[f]`, `p.[f]` of a view `p` of one), what
/// a by-borrow `match` binder of one borrows, and the contents of a `Box` one is, never through
/// another dereference (`&`, `Rc`, `Arc`, `Ref`, `Gen`, `Ptr`: what they reach is not the
/// value's to own, and may hold it again). A `let x = &p` of a place is followed as `&p`. A
/// shared borrow freezes the value, `Box` contents included (W-Type clause 15), so its
/// ownership tree is finite and fixed while the op runs. Names are followed by binding
/// (`Bindings`), so a binder shadowing a name is a binding of its own; a binding the clause
/// assigns or borrows `&mut` is not followed.
struct Places<'a> {
    idx: &'a Decls<'a>,
    /// The clause's value bindings and the one each name resolves to.
    names: Bindings<'a>,
    /// The first parameter's binding, when followed, and the type it borrows.
    recv: Option<(usize, &'a Ty)>,
    /// Variant views of parts, by binding, each with whether its scrutinee is strict.
    views: HashMap<usize, bool>,
    /// Bindings holding a shared borrow of a place: a by-borrow `match` binder (of a payload
    /// field, a strict part) or a `let` of `&p`, with what they borrow.
    refs: HashMap<usize, (bool, PlaceTy<'a>)>,
}

impl<'a> Places<'a> {
    fn of(idx: &'a Decls<'a>, cl: &'a Clause, borrows_first: bool) -> Self {
        let mut p = Places {
            idx,
            names: Bindings::of(&[(&cl.params, &cl.body)]),
            recv: None,
            views: HashMap::new(),
            refs: HashMap::new(),
        };
        let Some(r) = cl.params.first().filter(|_| borrows_first) else {
            return p;
        };
        let Ty::Borrow(Mutability::Shared, t, _) = &r.ty else {
            return p;
        };
        // No `match &mut` takes a followed binding as its scrutinee: each holds a shared borrow
        // or is a variant view, which such a `match` rejects (W-Type, W-FieldLoop).
        let mut written = HashSet::new();
        walk_block(&cl.body, &mut |e| {
            if let ExprKind::Assign(l, _) | ExprKind::Borrow(Mutability::Mut, l) = &e.kind {
                written.extend(rebound(&p.names, l))
            }
        });
        // The clause's parameters are its first bindings.
        if written.contains(&0) {
            return p;
        }
        p.recv = Some((0, t));
        for i in (0..p.names.len()).filter(|i| !written.contains(i)) {
            match p.names.binding(i) {
                Bind::Let(init) => {
                    if let ExprKind::Borrow(Mutability::Shared, s) = &init.kind
                        && let Some(place) = p.place(s)
                    {
                        p.refs.insert(i, place);
                    }
                }
                Bind::Arm(m) => match &m.kind {
                    ExprKind::Match {
                        mode: MatchMode::Borrow(Mutability::Shared),
                        scrutinee,
                        ..
                    } => {
                        if p.place(scrutinee).is_some() {
                            p.refs.insert(i, (true, PlaceTy::Opaque));
                        }
                    }
                    ExprKind::VariantMatch {
                        mutability: Mutability::Shared,
                        scrutinee,
                        ..
                    }
                    | ExprKind::ReflectMatch {
                        mutability: Mutability::Shared,
                        scrutinee,
                        ..
                    } => {
                        if let Some((strict, _)) = p.place(scrutinee) {
                            p.views.insert(i, strict);
                        }
                    }
                    _ => {}
                },
                Bind::Param(_) | Bind::Index => {}
            }
        }
        p
    }

    /// The binding `x`, a name, resolves to, when it holds a borrow of a place.
    fn borrowed(&self, x: &Expr) -> Option<&(bool, PlaceTy<'a>)> {
        self.refs.get(&self.names.get(x)?)
    }

    /// Whether `x`, a name, is the clause's first parameter.
    fn is_recv(&self, x: &Expr) -> bool {
        self.recv.is_some_and(|(r, _)| self.names.get(x) == Some(r))
    }

    /// Whether argument `a` borrows a strict part: `&p` of one, or a name holding a borrow of
    /// one.
    fn descends(&self, a: &'a Expr) -> bool {
        match &a.kind {
            ExprKind::Borrow(Mutability::Shared, p) => self.place(p).is_some_and(|(s, _)| s),
            ExprKind::Var(_) => self.borrowed(a).is_some_and(|(s, _)| *s),
            _ => false,
        }
    }

    /// The place `e` names under `*r`, with whether it is strict.
    fn place(&self, e: &'a Expr) -> Option<(bool, PlaceTy<'a>)> {
        let (_, t) = self.recv?;
        match &e.kind {
            ExprKind::Deref(b, caps) if caps.is_empty() => match &b.kind {
                ExprKind::Var(_) if self.is_recv(b) => Some((false, PlaceTy::Of(Cow::Borrowed(t)))),
                // A name holding no borrow of a place reaches none, a view included.
                ExprKind::Var(_) => self.borrowed(b).cloned(),
                _ => match self.place(b)?.1 {
                    PlaceTy::Of(Cow::Borrowed(Ty::Boxed(_, u))) => {
                        Some((true, PlaceTy::Of(Cow::Borrowed(&**u))))
                    }
                    PlaceTy::Of(Cow::Owned(Ty::Boxed(_, u))) => {
                        Some((true, PlaceTy::Of(Cow::Owned(*u))))
                    }
                    _ => None,
                },
            },
            ExprKind::Var(_) => {
                let i = self.names.get(e)?;
                self.views.get(&i).map(|&s| (s, PlaceTy::View))
            }
            ExprKind::Field(b, f) => {
                let PlaceTy::Of(bt) = self.base(b)?.1 else {
                    return None;
                };
                let Ty::Named(s, _, args) = &*bt else {
                    return None;
                };
                let sd = self.idx.struct_decl(s)?;
                let ft = &sd.fields.iter().find(|p| p.name == *f)?.ty;
                let ft = subst_cow(ft, &subst_for(&sd.tparams, args));
                Some((true, PlaceTy::Of(Cow::Owned(ft.into_owned()))))
            }
            ExprKind::ReflectField(b, _) => match self.base(b)?.1 {
                PlaceTy::View => Some((true, PlaceTy::Opaque)),
                PlaceTy::Of(bt) if matches!(&*bt, Ty::Named(..) | Ty::Param(_)) => {
                    Some((true, PlaceTy::Opaque))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A projection's base: a place, or `r` or a name holding a borrow, which `x.f` reads
    /// through, with the boxes `x.f` and `x.[f]` see through peeled (a `Box`'s contents are a
    /// strict part).
    fn base(&self, b: &'a Expr) -> Option<(bool, PlaceTy<'a>)> {
        let (strict, p) = match (&b.kind, self.recv) {
            (ExprKind::Var(_), Some((_, t))) if self.is_recv(b) => {
                Some((false, PlaceTy::Of(Cow::Borrowed(t))))
            }
            (ExprKind::Var(_), _) if self.borrowed(b).is_some() => self.borrowed(b).cloned(),
            _ => self.place(b),
        }?;
        Some((strict, p.unboxed()))
    }
}

impl<'a> PlaceTy<'a> {
    /// The type under every `Box` this one is.
    fn unboxed(self) -> Self {
        match self {
            PlaceTy::Of(Cow::Borrowed(Ty::Boxed(_, u))) => {
                PlaceTy::Of(Cow::Borrowed(&**u)).unboxed()
            }
            PlaceTy::Of(Cow::Owned(Ty::Boxed(_, u))) => PlaceTy::Of(Cow::Owned(*u)).unboxed(),
            p => p,
        }
    }
}

/// The binding an assignment or `&mut` borrow of `e` may rebind: the one `e` resolves to, when a
/// name. A write through a place under a name (a `Gen` node's field, `*[pn] r.g`) leaves the
/// name borrowing what it did; a write into what a shared borrow freezes is W-Type.
fn rebound(names: &Bindings, e: &Expr) -> Option<usize> {
    match &e.kind {
        ExprKind::Var(_) => names.get(e),
        _ => None,
    }
}
