//! Declarations, `main`, and the instance worklist: functions, handlers and drop glue, each
//! checked once under its capability bounds once its callees' summaries are known. The driver
//! (`Driver`) owns the rounds; each instance check is a function of its unit and what the
//! driver lends it (`View`), memoised across runs (`memo`).

use std::hash::{BuildHasher, BuildHasherDefault};
use std::sync::Arc;

use super::*;
use crate::fxhash::FxHasher;
use memo::disk::{Disk, Persisted};
use memo::{DeclMemo, Entry, EvalPlace, Memo, Prior, Reuse, Skeleton, UnitName};
use view::GlueRead;
use view::Reads;
use workers::{Job, Pool, Setup};

/// What a round leaves: every instance's published summary.
type RoundState = Vec<Option<Arc<InstSummary>>>;

/// The body instance of a function, handler or drop glue: checked once under its capability
/// bounds (R-Bound); each call or `destroy` instantiates its summary with what it supplies.
pub(in crate::check) struct Inst<'p> {
    pub(in crate::check) unit: Unit<'p>,
    /// Its unit by name, shared by the memo entries that name it; diagnostics name the
    /// instance as it prints.
    pub(in crate::check) name: Arc<UnitName>,
    pub(in crate::check) site: Span,
    /// Its last check: what it read (the summaries it used among them), its summary and its
    /// diagnostics; `None` until checked.
    last: Option<Arc<Entry>>,
    /// The instance of each summary `last` read and the struct of each of its uses of the
    /// drop-glue memo, in order: what `Driver::replay_last` compares.
    read: Vec<usize>,
    glue: Vec<&'p str>,
    /// The check whose summary the previous round published (`View::publish`).
    published: Option<Arc<Entry>>,
    /// Instances whose checks used its summary, or whose bodies name it (`Driver::order_calls`).
    callers: BTreeSet<usize>,
    queued: bool,
    /// No unit of the program's own, nor one a body names: a check found it by reading it
    /// (`settle`). `hold_back` has such units checked first.
    found: bool,
    /// Its check this round was offered to the workers (`Driver::offer`) and not yet taken
    /// back.
    offered: bool,
}

/// What the check of the declarations found (`Checker::check_declarations`).
pub(in crate::check) struct DeclCheck<'p> {
    /// Its diagnostics, before any instance's.
    diags: Vec<Diag>,
    /// Where a name is declared a second time (W-Name).
    twice: HashSet<Span>,
    /// The code units to check (`Index::units`), kind by kind; `None` when a name is declared
    /// twice, which leaves every lookup in a body ambiguous.
    units: Option<[Vec<(Span, Unit<'p>)>; 5]>,
    /// What a later run over the program with other values replays (`replay_declarations`).
    memo: Arc<DeclMemo>,
}

/// What one instance check found (`Checker::check_instance`): its memo entry's contents.
pub(in crate::check) struct UnitCheck<'p> {
    pub(in crate::check) summary: InstSummary,
    pub(in crate::check) diags: Vec<Diag>,
    pub(in crate::check) residual: BTreeSet<Atom>,
    pub(in crate::check) literals: Literals,
    pub(in crate::check) reads: Reads<'p>,
}

/// The per-program driver: the declarations' check, then rounds of instance checks (`run`)
/// over the worklist, each check run by `c` against `view` or reused from an earlier run's memo.
pub(in crate::check) struct Driver<'p> {
    pub(in crate::check) c: Checker<'p>,
    /// What the driver lends every check: each unit's instance and the summaries the previous
    /// round published, with the round's drop-glue memo.
    pub(in crate::check) view: View<'p>,
    /// Every body instance, in discovery order.
    pub(in crate::check) insts: Vec<Inst<'p>>,
    /// Instances to check in the current round (`run`), and those queued for the next.
    work: VecDeque<usize>,
    /// Those of `work` queued since the workers were last offered checks (`offer`).
    unoffered: Vec<usize>,
    /// Instances that read the drop-glue memo: checked again when a ghost call's `get` atoms
    /// grow.
    glue_users: BTreeSet<usize>,
    /// The functions some drop body calls: the only ones a ghost check of glue reads.
    glue_calls: FxSet<&'p str>,
    /// What this run may reuse of an earlier one (`Memo::reusable`).
    reuse: Reuse<'p>,
    /// The certificates of an earlier process's run this run may replay (`disk::Disk`).
    disk: Option<Disk<'p>>,
    /// Every check this run ran or reused, in order.
    memo: Memo,
    /// The checks run, by instance; the rest were reused.
    pub(in crate::check) ran: Vec<usize>,
    pub(in crate::check) reused: usize,
    /// The checks an instance's last check stood in for, every read of it reading the same
    /// (`replay_last`).
    pub(in crate::check) replayed: usize,
    /// Per instance, the distinct summaries it has published, and the index there of its
    /// current one (`u32::MAX` for none): a round's state by value, so `run` finds a repeated
    /// one by hash instead of comparing it with every earlier round's.
    versions: Vec<Vec<Arc<InstSummary>>>,
    version: Vec<u32>,
    /// The embedded std's units the run need not check for its callers of `pub fn`s, their facts
    /// being known (`Persisted::embedded`): `settle` and `check_units` read it.
    embedded: Option<&'p Embedded<'p>>,
    /// The threads the rounds' checks run on (`run`).
    threads: usize,
    /// The checks workers ran that the run adopted (`fresh_check`), the checks it offered them
    /// (`offer`) and the workers it started (`Pool::offer`).
    #[cfg(test)]
    adopted: usize,
    #[cfg(test)]
    offers: usize,
    #[cfg(test)]
    workers: usize,
}

impl<'p> Checker<'p> {
    /// The check of `unit`'s body instance, instance `id`, against what the driver lends it
    /// (`view`), from a clean start (`begin_unit`): one pass of the probe.
    pub(in crate::check) fn check_instance(
        &mut self,
        unit: Unit<'p>,
        id: usize,
        view: &mut View<'p>,
    ) -> UnitCheck<'p> {
        std::mem::swap(&mut self.view, view);
        self.begin_unit();
        if let Some(p) = &mut self.probe {
            p.begin();
        }
        let summary = self.check_unit(unit);
        let diags = std::mem::take(&mut self.diags);
        let residual = std::mem::take(&mut self.residual);
        let literals = std::mem::take(&mut self.literals);
        if let Some(p) = &mut self.probe {
            p.end(id);
        }
        let reads = self.view.end();
        std::mem::swap(&mut self.view, view);
        UnitCheck {
            summary,
            diags,
            residual,
            literals,
            reads,
        }
    }

    /// The index the run checked with and the probe it recorded into.
    pub(in crate::check) fn finish(self) -> (Index<'p>, Option<Box<probe::Probe<'p>>>) {
        (self.idx, self.probe)
    }

    /// The check of the program's declarations, before any instance, against `view` (a ghost
    /// check of drop glue memoises its body there): W-Name's duplicates and built-in names,
    /// every declaration (`check_decls`), and, when no name is declared twice, `main`'s and the
    /// tests' roots (`check_root`).
    pub(in crate::check) fn check_declarations(&mut self, view: &mut View<'p>) -> DeclCheck<'p> {
        std::mem::swap(&mut self.view, view);
        let prog = self.idx.program();
        let mut names: HashSet<&str> = HashSet::new();
        let mut twice = HashSet::new();
        for (n, span) in namespace(prog) {
            if !names.insert(n) {
                self.err(Rule::Name, span, format!("`{n}` is declared twice"));
                twice.insert(span);
            }
            if Builtin::from_name(n).is_some() {
                self.err(Rule::Name, span, format!("`{n}` is a built-in"));
            }
        }
        let evals = self.check_decls();
        // Every lookup of a twice-declared name in a body is ambiguous: the index, the call
        // graph and the installation cycles (R-With) may each pick another declaration.
        let roots = twice.is_empty().then(|| self.check_root());
        // No memo entry keys on what the declarations read: it is forgotten with their rows.
        self.view.end();
        let (diags, evals) = valueless(&self.diags, &evals);
        let memo = DeclMemo {
            diags,
            evals,
            twice: twice.clone(),
            roots: (roots.as_ref()).map(|r| r.iter().map(|n| n.to_string()).collect()),
            glue: self.view.glue_memo(),
        };
        std::mem::swap(&mut self.view, view);
        DeclCheck {
            diags: std::mem::take(&mut self.diags),
            twice,
            units: roots.map(|r| self.idx.units(&r)),
            memo: Arc::new(memo),
        }
    }

    /// `check_declarations` of a program whose declarations `memo` checked, filled with other
    /// values that none of them reads (`memo::Reuse::decls`): its diagnostics, each `const`'s
    /// evaluation reported as it now stands, and the drop-glue memo it left `view`.
    pub(in crate::check) fn replay_declarations(
        &mut self,
        memo: Arc<DeclMemo>,
        view: &mut View<'p>,
    ) -> DeclCheck<'p> {
        let prog = self.idx.program();
        let mut next = 0;
        for e in &memo.evals {
            self.diags.extend_from_slice(&memo.diags[next..e.before]);
            next = e.before;
            self.report_eval(&prog.consts[e.konst]);
        }
        self.diags.extend_from_slice(&memo.diags[next..]);
        view.restore_glue(&memo.glue, &self.idx);
        let units = memo.roots.as_ref().map(|rs| {
            let decl = |r: &String| self.idx.fn_decl(r).expect("a memoised root");
            let roots = rs.iter().map(|r| decl(r).name.as_str()).collect();
            self.idx.units(&roots)
        });
        let out = DeclCheck {
            diags: std::mem::take(&mut self.diags),
            twice: memo.twice.clone(),
            units,
            memo,
        };
        #[cfg(debug_assertions)]
        {
            let mut cold = Checker::new(Index::new(prog), None, None);
            let mut cold_view = View::default();
            let cold = cold.check_declarations(&mut cold_view);
            assert!(
                cold.diags == out.diags
                    && cold.twice == out.twice
                    && cold.memo.roots == out.memo.roots
                    && view.same_glue(&cold_view),
                "a replayed declarations' check differs from the one it replaces"
            );
        }
        out
    }
}

/// `diags`, a declarations' check's, as `DeclMemo` keeps them: but each `const`'s evaluation,
/// which `evals` places, whether or not it reported there.
fn valueless(diags: &[Diag], evals: &[EvalSlot]) -> (Vec<Diag>, Vec<EvalPlace>) {
    let mut kept = Vec::with_capacity(diags.len());
    let mut places = Vec::with_capacity(evals.len());
    let mut next = 0;
    for e in evals {
        kept.extend_from_slice(&diags[next..e.at]);
        places.push(EvalPlace {
            before: kept.len(),
            konst: e.konst,
        });
        next = e.at + usize::from(e.reported);
    }
    kept.extend_from_slice(&diags[next..]);
    (kept, places)
}

impl<'p> Driver<'p> {
    /// The whole check of `prog`, with `probe` recording what it believes; returns every
    /// diagnostic, empty when the program is accepted.
    pub(in crate::check) fn check_program(
        prog: &'p Program,
        probe: Option<Box<probe::Probe<'p>>>,
    ) -> (Self, Vec<Diag>) {
        Self::check_program_watched(prog, probe, None, None, None, None, *workers::THREADS)
    }

    /// `check_program`, reusing the checks of `prev`, a run over another program (`Prior`),
    /// whose key is unchanged (`memo`), and checking only the code units of the items in `only`
    /// and what their checks read, when given (`check::report_reach`); `None` if `watch`'s
    /// cancel becomes true during the run, which `Checker::poll_cancel` abandons by unwinding
    /// to here. Any other panic goes on unwinding.
    pub(in crate::check) fn check_program_cancellable(
        prog: &'p Program,
        probe: Option<Box<probe::Probe<'p>>>,
        only: Option<&ItemSet>,
        prev: Option<(Prior<'_>, Memo)>,
        persisted: Option<&'p Persisted<'p>>,
        watch: Option<Watch<'p>>,
    ) -> Option<(Self, Vec<Diag>)> {
        let threads = *workers::THREADS;
        let run =
            || Self::check_program_watched(prog, probe, only, prev, persisted, watch, threads);
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
            Ok(done) => Some(done),
            Err(payload) if payload.is::<Cancelled>() => None,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    /// `check_program_cancellable`'s run, its checks on `threads` threads.
    fn check_program_watched(
        prog: &'p Program,
        probe: Option<Box<probe::Probe<'p>>>,
        only: Option<&ItemSet>,
        prev: Option<(Prior<'_>, Memo)>,
        persisted: Option<&'p Persisted<'p>>,
        watch: Option<Watch<'p>>,
        threads: usize,
    ) -> (Self, Vec<Diag>) {
        let skeleton = match &prev {
            Some((Prior::Filled(_), m)) => m.skeleton.clone(),
            Some((Prior::Program(_), _)) | None => None,
        };
        #[cfg(debug_assertions)]
        if let Some(s) = &skeleton {
            let idx = Index::new(prog);
            assert!(
                *s.live == Liveness::new(prog)
                    && s.expansive == idx.expansive()
                    && (s.divergence.as_ref()).is_none_or(|d| d == idx.shared_divergence()),
                "a filled program's syntax differs from the one it was filled from"
            );
        }
        let (idx, live) = match skeleton {
            Some(s) => (
                Index::with_parts(prog, Some(s.expansive), s.divergence),
                s.live,
            ),
            None => (Index::new(prog), Arc::new(Liveness::new(prog))),
        };
        let reuse = prev.map_or_else(Reuse::default, |(old, m)| m.reusable(old, &idx));
        let disk = persisted.and_then(|p| Disk::new(p.certs?, p.key, &idx));
        let finite = idx.finite();
        let skeleton = Skeleton {
            live: Arc::clone(&live),
            expansive: idx.expansive(),
            divergence: None,
        };
        let mut d = Driver {
            c: Checker::with_live(idx, live, probe, watch.map(|w| w.cancel)),
            view: View::default(),
            insts: Vec::new(),
            work: VecDeque::new(),
            unoffered: Vec::new(),
            glue_users: BTreeSet::new(),
            glue_calls: FxSet::default(),
            reuse,
            disk,
            memo: Memo {
                entries: Vec::new(),
                kept: Vec::new(),
                finite,
                decls: None,
                skeleton: Some(skeleton),
            },
            ran: Vec::new(),
            reused: 0,
            replayed: 0,
            versions: Vec::new(),
            version: Vec::new(),
            embedded: persisted.and_then(|p| p.embedded),
            threads,
            #[cfg(test)]
            adopted: 0,
            #[cfg(test)]
            offers: 0,
            #[cfg(test)]
            workers: 0,
        };
        let mut decls = match d.reuse.decls.take() {
            Some(memo) => d.c.replay_declarations(memo, &mut d.view),
            None => d.c.check_declarations(&mut d.view),
        };
        d.memo.decls = Some(Arc::clone(&decls.memo));
        if let Some(units) = decls.units.take() {
            d.check_units(prog, units, only, watch.map(|w| w.progress));
        }
        // What this run could have reused stays reusable: of units it did not check, and, where
        // it checked some only, of the others too. The check of the whole program that follows
        // may reach a unit before what it reads, and so read what this run never published.
        let reuse = std::mem::take(&mut d.reuse);
        d.memo.kept = match only {
            Some(_) => reuse.unused(&d.memo.entries),
            None => reuse.unchecked(&d.view),
        };
        let diags = d.finish(decls);
        (d, diags)
    }

    /// Checks every function of the user's files once, `main` and each test under the root's
    /// capabilities if among `units` (else not at all) and every other one under its bounds (R-Bound), and what they reach; only the
    /// units of the items in `only`, when given, and what they reach. A prelude unit, and a
    /// unit of a std module the program loads, is checked where a check reads it (`settle`):
    /// each is the same text in every program and names only its own library's items, the
    /// prelude is checked whole by `check::report_reach` over all its items (decision 834) and
    /// a std module by its own check as the entry (`weir check --lib`; decision 2440). Under
    /// `embedded` no reader looks into a covered unit, so a library unit that is not covered is
    /// checked at once (decision 16427). Tells `progress` after each instance check.
    fn check_units(
        &mut self,
        prog: &'p Program,
        lists: [Vec<(Span, Unit<'p>)>; 5],
        only: Option<&ItemSet>,
        progress: Option<&dyn Fn(Progress)>,
    ) {
        for mut units in lists {
            units.retain(|(site, unit)| match only {
                Some(o) => o.contains(&site.item),
                None if prog.library(site.file) => self.embedded.is_some_and(|e| !e.covers(*unit)),
                None => !prog.interfaces.imports.contains(&site.file),
            });
            units.sort_by_key(|u| u.0);
            for (site, unit) in units {
                self.instance(unit, site);
            }
        }
        self.order_calls(prog);
        self.run(progress);
    }

    /// Notes, before any check, the calls and installations written in the bodies of the
    /// instances and of what they reach: `hold_back` then has the first round check a unit
    /// after those it reads, not against the top of their summaries and again. A declared
    /// function's callers read its entry, so nothing waits for its body. A read no call shows
    /// (glue, a canonical handler) only costs the reader a second check.
    fn order_calls(&mut self, prog: &'p Program) {
        let bodies: FxMap<Unit<'p>, Vec<&'p Block>> = unit_bodies(prog)
            .map(|(u, _, bs)| (u, bs.into_iter().map(|(_, b)| b).collect()))
            .collect();
        for b in (bodies.iter())
            .filter(|(u, _)| matches!(u, Unit::Drop(_)))
            .flat_map(|(_, b)| b)
        {
            walk_block(b, &mut |e| {
                if let ExprKind::Call { callee, .. } = &e.kind {
                    self.glue_calls.insert(callee);
                }
            });
        }
        let mut id = 0;
        while let Some(inst) = self.insts.get(id) {
            let idx = &self.c.idx;
            let mut reads: Vec<(Unit<'p>, Span)> = Vec::new();
            for b in bodies.get(&inst.unit).into_iter().flatten() {
                walk_block(b, &mut |e| match &e.kind {
                    ExprKind::Call { callee, .. } => {
                        if !prog.interfaces.entries.contains_key(callee)
                            && let Some(f) = idx.fn_decl(callee)
                            && !idx.opaque(callee)
                        {
                            reads.push((Unit::Fn(&f.name), f.span));
                        }
                    }
                    ExprKind::With { handler, .. } => {
                        reads.extend(
                            (idx.handler(handler)).map(|h| (Unit::Handler(&h.name), h.span)),
                        );
                    }
                    _ => {}
                });
            }
            for (unit, span) in reads {
                let callee = self.instance(unit, span);
                self.insts[callee].callers.insert(id);
            }
            id += 1;
        }
    }

    /// Every diagnostic once: the declarations' (`decls`), then each
    /// instance's in discovery order. An item whose reach names a `const` without a value
    /// reports nothing but W-Const and R-Comptime: its checks may read the missing value
    /// (R-Comptime clause 2). A name declared twice is always reported: it is why no `const`
    /// was evaluated. Where nothing says why such a `const` has no value, all is reported: what
    /// is found wrong is never left out of a report that is then empty (decision 17304).
    fn finish(&self, decls: DeclCheck<'p>) -> Vec<Diag> {
        let DeclCheck {
            diags: mut out,
            twice,
            ..
        } = decls;
        for i in &self.insts {
            let e = i.last.as_ref().expect("every instance was checked");
            out.extend(e.diags.iter().cloned());
        }
        // A failure that a `pub` default of an unpublished function causes is that function's
        // (R-Interface, `Diag::relocate`).
        for d in &mut out {
            if let Some(decl) = d.relocate.take() {
                let mut moved = Diag::new(Rule::Bound, decl.param.span, decl.core());
                moved.declare = Some(decl);
                *d = moved;
            }
        }
        let mut seen = FxSet::default();
        out.retain(|d| seen.insert((d.rule, d.span, d.msg.clone())));
        drop_repeated_wants(&mut out);
        // A program redeclaring a prelude name makes the prelude's own uses of it ambiguous
        // (`FixedBuffer`'s clauses of a user `Alloc`): only the redeclaration is reported.
        if !twice.is_empty() {
            out.retain(|d| d.span.file != FileId::Prelude || twice.contains(&d.span));
        }
        let kept = |d: &Diag| {
            matches!(d.rule, Rule::Const | Rule::Comptime)
                || (d.rule == Rule::Name && twice.contains(&d.span))
        };
        // Computed only where it may remove one: an accepted program never asks.
        let silenced = (out.iter().any(|d| !kept(d)))
            .then(|| self.c.const_graph.as_ref().map(ConstGraph::silenced))
            .flatten();
        if let Some(silenced) = silenced {
            let told = |d: &Diag| kept(d) || !silenced.contains(&d.span.item);
            if out.iter().any(told) {
                out.retain(told);
            }
        }
        out
    }

    /// Instance `id`'s published summary; `None` until checked.
    #[cfg(any(test, debug_assertions))]
    pub(in crate::check) fn summary(&self, id: usize) -> Option<&Arc<InstSummary>> {
        self.view.summary(id)
    }

    /// The probe the run recorded into.
    pub(in crate::check) fn probe(self) -> Option<Box<probe::Probe<'p>>> {
        self.c.finish().1
    }

    /// The body instance of `unit`, created and queued when first reached.
    fn instance(&mut self, unit: Unit<'p>, site: Span) -> usize {
        if let Some(id) = self.view.instance_of(unit) {
            return id;
        }
        let id = self.view.new_instance(unit);
        self.insts.push(Inst {
            unit,
            name: Arc::new(UnitName::of(unit)),
            site,
            last: None,
            read: Vec::new(),
            glue: Vec::new(),
            published: None,
            callers: BTreeSet::new(),
            queued: false,
            found: false,
            offered: false,
        });
        self.versions.push(Vec::new());
        self.version.push(u32::MAX);
        self.enqueue(id);
        id
    }

    /// The body instance of `unit`, which a check found by reading it.
    fn found(&mut self, unit: Unit<'p>) -> usize {
        let id = self.instance(unit, self.c.decl_span(unit));
        self.insts[id].found = true;
        id
    }

    fn enqueue(&mut self, id: usize) {
        let inst = &mut self.insts[id];
        if !inst.queued {
            inst.queued = true;
            self.work.push_back(id);
            self.unoffered.push(id);
        }
    }

    /// Rounds (core.md §3.7, *Rounds*): every queued instance, and every one created on the
    /// way, is checked against the summaries the previous round published, then the round's
    /// summaries are published at once and the instances that used a changed one are queued
    /// for the next round, so the result does not depend on the order of checks. Rounds that
    /// repeat an earlier state would never end: they start over from the bounds they went
    /// round (`settle_bounds`). An instance that
    /// another queued one may still change waits for it (`hold_back`). Over more than
    /// one thread (`workers::THREADS`) and with no probe, workers run the checks ahead
    /// (`offer`), each taken back in this order (`check_instance`).
    fn run(&mut self, progress: Option<&dyn Fn(Progress)>) {
        let threads = self.threads;
        if threads < 2 || self.c.probe.is_some() {
            return self.rounds(progress, None);
        }
        // The driver mostly waits for the check it takes back next, so each thread is a worker.
        std::thread::scope(|s| {
            let mut pool = Pool::new(s, threads);
            self.rounds(progress, Some(&mut pool));
            #[cfg(test)]
            {
                self.workers = pool.started();
            }
        });
    }

    /// `run`'s rounds, offering their checks to `pool`'s workers when given.
    fn rounds(
        &mut self,
        progress: Option<&dyn Fn(Progress)>,
        mut pool: Option<&mut Pool<'_, '_, 'p>>,
    ) {
        let mut states: Vec<RoundState> = Vec::new();
        // Each round's state by its summaries' versions and its queue, to its first round.
        let mut seen: HashMap<(Vec<u32>, BTreeSet<usize>), usize> = HashMap::new();
        let (mut round, mut checked) = (0, 0);
        loop {
            round += 1;
            let mut done = Vec::new();
            let held = self.hold_back(states.is_empty());
            // The round's view, which the workers fork, made at its first offer.
            let mut base = None;
            loop {
                self.offer(pool.as_deref_mut(), &mut base);
                let Some(id) = self.work.pop_front() else {
                    break;
                };
                self.c.poll_cancel();
                self.insts[id].queued = false;
                let entry = self.check_instance(id, pool.as_deref());
                if let Some(p) = pool.as_deref()
                    && base.is_some()
                {
                    let made = self.insts[id].glue.iter().zip(&entry.glue);
                    p.learn(made.filter_map(|(&s, g)| match g {
                        GlueRead::End(_, v) => Some((s, v.clone())),
                        GlueRead::Cached(..) | GlueRead::Start(_) => None,
                    }));
                }
                done.push((id, entry));
                checked += 1;
                if let Some(tell) = progress {
                    tell(Progress {
                        round,
                        checked,
                        queued: self.work.len(),
                    });
                }
            }
            self.unoffered.extend(&held);
            self.work.extend(held);
            self.publish(done);
            if self.work.is_empty() {
                return;
            }
            let state: RoundState = self.view.state();
            let at = (self.version.clone(), self.work.iter().copied().collect());
            let k = *seen.entry(at).or_insert(states.len());
            if k < states.len() {
                self.settle_bounds(&states, k);
                states.clear();
                seen.clear();
                // The workers' checkers hold what they learnt of the rounds left behind.
                pool = None;
                continue;
            }
            states.push(state);
        }
    }

    /// Takes out of the queue the instances that another queued one may still change, by the
    /// calls written and the summary reads found so far, unless the two are on one cycle:
    /// checked now, each would be checked again once for every call between them.
    ///
    /// The glue and canonical handlers most units read are named by no call: a check finds them
    /// (`Inst::found`). So the `first` round checks a sample of a large program's units, and a
    /// round with such a unit due checks those alone, that the rest read them once settled.
    ///
    /// Handlers that install one another are checked in the first round whatever they call,
    /// from the top of every summary, as the kernel model checks them (`KW.check`): what their
    /// rounds reach, or that they reach nothing, may depend on where they start (decision 3602).
    fn hold_back(&mut self, first: bool) -> Vec<usize> {
        const SAMPLE: usize = 64;
        if self.work.len() < 2 {
            return Vec::new();
        }
        let callers: Vec<Vec<usize>> = (self.insts.iter())
            .map(|i| i.callers.iter().copied().collect())
            .collect();
        let mut waits = vec![false; self.insts.len()];
        let mut early: Vec<usize> = Vec::new();
        // Components come callers first, so from the last each is decided before its callers.
        for comp in tarjan(&callers).iter().rev() {
            let wait = comp.iter().any(|&m| waits[m]);
            if !wait && !comp.iter().any(|&m| self.insts[m].queued) {
                continue;
            }
            for &m in comp {
                for &c in &callers[m] {
                    waits[c] = true;
                }
            }
            // A cycle's own calls hold none of it back.
            for &m in comp {
                waits[m] = wait;
            }
            if first
                && comp.len() > 1
                && (comp.iter()).any(|&m| matches!(self.insts[m].unit, Unit::Handler(_)))
            {
                early.extend(comp);
            }
        }
        for &m in &early {
            waits[m] = false;
        }
        let mut ready: Vec<usize> = self.work.iter().copied().filter(|&id| !waits[id]).collect();
        if first && ready.len() > 2 * SAMPLE {
            // By its name: an edit elsewhere leaves a unit in the sample or out of it, and with that
            // what its check reads (decision 17391).
            let one_in = 1 << (ready.len() / SAMPLE).ilog2();
            let hash = BuildHasherDefault::<FxHasher>::default();
            let sampled = |id: usize| (hash.hash_one(&*self.insts[id].name) >> 48) % one_in == 0;
            let picked: Vec<usize> = ready.iter().copied().filter(|&id| sampled(id)).collect();
            if !picked.is_empty() {
                ready = picked;
            }
            ready.extend(early);
        } else if ready.iter().any(|&id| self.insts[id].found) {
            ready.retain(|&id| self.insts[id].found);
        }
        let mut held = vec![true; self.insts.len()];
        for &id in &ready {
            held[id] = false;
        }
        let back = self.work.iter().copied().filter(|&id| held[id]).collect();
        self.work.retain(|&id| !held[id]);
        self.unoffered.retain(|&id| !held[id]);
        back
    }

    /// Publishes a round's summaries; queues the instances that used one that changed.
    fn publish(&mut self, done: Vec<(usize, Arc<Entry>)>) {
        let mut changed = Vec::new();
        for (id, entry) in done {
            let old = self.view.summary(id);
            if old == Some(&entry.summary) {
                continue;
            }
            // A ghost call (drop glue's `get` atoms) reads a function's summary without being
            // its caller: when its `get` atoms change, the memoised drop rows and the instances
            // that read them are stale (decision 64).
            if matches!(self.insts[id].unit, Unit::Fn(n) if self.glue_calls.contains(n))
                && old.map(|s| &s.gets) != Some(&entry.summary.gets)
            {
                self.view.forget_glue();
                for u in std::mem::take(&mut self.glue_users) {
                    self.enqueue(u);
                }
            }
            let vs = &mut self.versions[id];
            let same =
                |s: &Arc<InstSummary>| Arc::ptr_eq(s, &entry.summary) || **s == *entry.summary;
            self.version[id] = match vs.iter().position(same) {
                Some(v) => v,
                None => {
                    vs.push(Arc::clone(&entry.summary));
                    vs.len() - 1
                }
            } as u32;
            self.view.publish(id, Arc::clone(&entry.summary));
            self.insts[id].published = Some(entry);
            changed.push(id);
        }
        for id in changed {
            let unit = &self.insts[id].name;
            let now = self.view.summary(id);
            let stale: Vec<usize> = (self.insts[id].callers.iter().copied())
                .filter(|&c| {
                    let last = self.insts[c].last.as_ref();
                    last.is_some_and(|e| {
                        (e.summaries.iter())
                            .any(|r| r.used && r.unit == *unit && now != Some(&r.summary))
                    })
                })
                .collect();
            for c in stale {
                self.enqueue(c);
            }
        }
    }

    /// Starts the rounds over, every unit from the bounds it had in each round of the cycle that
    /// `states[k]` begins, met, or, where the rounds already start from all of those, in every
    /// round since they last started (R-Bound clause 20).
    ///
    /// A failure is blamed on its first fact that the unit's bounds can remove, and a cause a
    /// later round adds to that fact moves the blame, so a need may come and go. Kept, needs only
    /// add up: each start is strictly narrower than the last, in finitely many components. From a
    /// start no round narrows, bounds stand still and the facts under them only grow from none,
    /// so those rounds end.
    fn settle_bounds(&mut self, states: &[RoundState], k: usize) {
        let mut floors = Arc::unwrap_or_clone(std::mem::take(&mut self.view.floors));
        let mut narrowed = false;
        for from in [&states[k..], states] {
            for (id, s) in from.iter().flat_map(|s| s.iter().enumerate()) {
                for c in s.iter().flat_map(|s| &s.why) {
                    let floor: &mut Vec<Constraint> =
                        floors.entry(self.insts[id].unit).or_default();
                    if !floor.iter().any(|f| f.need == c.need) {
                        floor.push(c.clone());
                        narrowed = true;
                    }
                }
            }
            if narrowed {
                break;
            }
        }
        assert!(
            narrowed,
            "internal checker error: rounds under settled bounds repeat a state (an analysis is not monotone)"
        );
        self.view.floors = Arc::new(floors);
        self.view.unpublish();
        self.version.fill(u32::MAX);
        for id in 0..self.insts.len() {
            let inst = &mut self.insts[id];
            (inst.last, inst.published) = (None, None);
            self.enqueue(id);
        }
    }

    /// Offers `pool`'s workers the checks queued since the last offer that no earlier check
    /// will stand in for, as far as the published summaries decide (`offered`), over `base`,
    /// this round's view, forked from the driver's at the first; with no pool, forgets them.
    fn offer(&mut self, pool: Option<&mut Pool<'_, '_, 'p>>, base: &mut Option<Arc<View<'p>>>) {
        let Some(pool) = pool else {
            self.unoffered.clear();
            return;
        };
        let mut unoffered = std::mem::take(&mut self.unoffered);
        for id in unoffered.drain(..) {
            if !self.offered(id) {
                continue;
            }
            let base = Arc::clone(base.get_or_insert_with(|| {
                pool.forked();
                Arc::new(self.view.fork())
            }));
            let inst = &mut self.insts[id];
            inst.offered = true;
            #[cfg(test)]
            {
                self.offers += 1;
            }
            let job = Job {
                id,
                unit: inst.unit,
                base,
            };
            pool.offer(job, || self.setup());
        }
        self.unoffered = unoffered;
    }

    /// Whether instance `id`'s check this round is worth offering to the workers: no check of
    /// an earlier run may stand in for it (`Reuse::replay`, `Disk::replay`), and its last
    /// check, if any, read a summary the previous round changed (`replay_last`, whose memo
    /// part the driver alone can judge).
    fn offered(&self, id: usize) -> bool {
        let inst = &self.insts[id];
        if self.reuse.has(inst.unit) || self.disk.as_ref().is_some_and(|d| d.has(inst.unit)) {
            return false;
        }
        let Some(last) = &inst.last else {
            return true;
        };
        let units = inst.read.iter().map(|&k| self.insts[k].unit);
        !self.view.sees(units.zip(&last.summaries))
    }

    /// What a worker builds its checker from: what the driver's index and checker share.
    pub(in crate::check) fn setup(&self) -> Setup<'p> {
        Setup {
            prog: self.c.idx.program(),
            live: Arc::clone(&self.c.live),
            expansive: self.c.idx.expansive(),
            divergence: Arc::clone(self.c.idx.shared_divergence()),
            cancel: self.c.cancel,
        }
    }

    /// Instance `id`'s check against the published summaries: its own last one or an earlier
    /// run's, if its reads see the same values now (`replay_last`, `Reuse::replay`), or else a
    /// check by `c`, or by a worker of `pool` that `c` would make (`fresh_check`).
    fn check_instance(&mut self, id: usize, pool: Option<&Pool<'_, '_, 'p>>) -> Arc<Entry> {
        let unit = self.insts[id].unit;
        // An offered check is taken back whichever check stands, and none stands in for it
        // (`offered`): a worker that ran it did no wasted work.
        let offered = std::mem::take(&mut self.insts[id].offered);
        let ahead = match pool {
            Some(p) if offered => p.take(id),
            _ => None,
        };
        if let Some(entry) = self.replay_last(id) {
            debug_assert!(!offered, "{}: offered, then replayed", self.insts[id].name);
            self.replayed += 1;
            self.memo.entries.push(Arc::clone(&entry));
            return entry;
        }
        let reused = self.reuse.replay(unit, &mut self.view);
        let entry = match reused {
            Some(e) => {
                debug_assert!(!offered, "{}: offered, then reused", self.insts[id].name);
                self.reused += 1;
                let read = self.settle(id, &e.reads, &e.reached, !e.entry.glue.is_empty());
                let idx = &self.c.idx;
                let glue = (e.entry.glue.iter())
                    .map(|g| {
                        (idx.struct_decl(g.name())
                            .expect("a replayed glue's struct")
                            .name)
                            .as_str()
                    })
                    .collect();
                let inst = &mut self.insts[id];
                (inst.read, inst.glue) = (read, glue);
                Arc::clone(&e.entry)
            }
            None => {
                // A certificate says nothing of settled bounds (`Checker::certify`).
                let settled = !self.view.floor(unit).is_empty();
                let disk = self
                    .disk
                    .as_mut()
                    .filter(|_| !settled)
                    .and_then(|d| d.replay(unit, &self.view, &self.c, self.memo.entries.len()));
                let UnitCheck {
                    summary,
                    diags,
                    residual,
                    literals,
                    reads,
                } = match disk {
                    Some(check) => {
                        debug_assert!(!offered, "{}: offered, then kept", self.insts[id].name);
                        self.reused += 1;
                        check
                    }
                    None => {
                        self.ran.push(id);
                        self.fresh_check(id, unit, ahead)
                    }
                };
                let units: Vec<(Unit<'p>, bool)> =
                    (reads.summaries.iter()).map(|r| (r.unit, r.used)).collect();
                let ids = self.settle(id, &units, &reads.reached, !reads.glue.is_empty());
                let names = ids
                    .iter()
                    .map(|&k| Arc::clone(&self.insts[k].name))
                    .collect();
                let glue = reads.glue.iter().map(|g| *g.name()).collect();
                let inst = &mut self.insts[id];
                (inst.read, inst.glue) = (ids, glue);
                let name = Arc::clone(&self.insts[id].name);
                Arc::new(Entry::new(
                    name,
                    reads,
                    names,
                    Arc::new(summary),
                    diags,
                    residual,
                    literals,
                ))
            }
        };
        self.memo.entries.push(Arc::clone(&entry));
        self.insts[id].last = Some(Arc::clone(&entry));
        entry
    }

    /// Instance `id`'s check by `c` over the view as it stands, or `ahead`, the check a worker
    /// ran of it this round, if that read what this one would read (`View::adopt`): a check is
    /// a function of its unit, the declarations and its reads (decision 338), so it is this
    /// one. A worker's panic, a cancel's among them, goes on unwinding here. Under debug
    /// assertions an adopted check is compared with one by `c`.
    fn fresh_check(
        &mut self,
        id: usize,
        unit: Unit<'p>,
        ahead: Option<std::thread::Result<UnitCheck<'p>>>,
    ) -> UnitCheck<'p> {
        if let Some(got) = ahead {
            let check = got.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
            #[cfg(debug_assertions)]
            let before = self.view.fork();
            if self.view.adopt(&check.reads) {
                #[cfg(debug_assertions)]
                self.assert_adopted(id, unit, &check, before);
                #[cfg(test)]
                {
                    self.adopted += 1;
                }
                return check;
            }
        }
        self.c.check_instance(unit, id, &mut self.view)
    }

    /// `got`, a worker's check of instance `id` adopted over `view` (`fresh_check`), is what a
    /// check by `c` over `view` finds and reads, and leaves the drop-glue memo as adopting it
    /// left it.
    #[cfg(debug_assertions)]
    fn assert_adopted(
        &mut self,
        id: usize,
        unit: Unit<'p>,
        got: &UnitCheck<'p>,
        mut view: View<'p>,
    ) {
        let fresh = self.c.check_instance(unit, id, &mut view);
        let name = &self.insts[id].name;
        let (r, g) = (&fresh.reads, &got.reads);
        let summaries = (r.summaries.len() == g.summaries.len())
            && (r.summaries.iter().zip(&g.summaries)).all(|(a, b)| {
                (a.unit, a.part, a.published, a.used) == (b.unit, b.part, b.published, b.used)
                    && a.summary.identical(&b.summary)
            });
        assert!(
            fresh.summary.identical(&got.summary),
            "{name}: adopted summary"
        );
        assert_eq!(fresh.diags, got.diags, "{name}: adopted diagnostics");
        assert_eq!(fresh.residual, got.residual, "{name}: adopted residual");
        assert_eq!(fresh.literals, got.literals, "{name}: adopted literals");
        assert!(summaries, "{name}: adopted summary reads");
        assert_eq!(r.glue, g.glue, "{name}: adopted glue reads");
        assert_eq!(r.diverges, g.diverges, "{name}: adopted divergence reads");
        assert_eq!(r.cycles, g.cycles, "{name}: adopted cycle reads");
        assert_eq!(r.reached, g.reached, "{name}: adopted reach");
        assert!(view.same_glue(&self.view), "{name}: adopted glue state");
    }

    /// Instance `id`'s last check, if the rounds queue it again though each read of that check
    /// reads the same now, each summary as published and the drop-glue memo stepping through the
    /// same states (`View::replay`, which leaves the memo as the check left it): a check is a
    /// function of its unit, the declarations and its reads (decision 338), so it would find what
    /// it found. Most are drop glue's users, all queued whenever a function's `get` atoms change
    /// (`publish`), which read the same glue again. Its readers and the units it reached have
    /// their instances, and its callers' edges stay; it uses the glue memo again. A run with a
    /// probe checks each time, the probe recording every check; under debug assertions the
    /// replay is compared with a check.
    fn replay_last(&mut self, id: usize) -> Option<Arc<Entry>> {
        if self.c.probe.is_some() {
            return None;
        }
        let inst = &self.insts[id];
        let last = Arc::clone(inst.last.as_ref()?);
        #[cfg(debug_assertions)]
        let before = self.view.fork();
        let units = inst.read.iter().map(|&k| self.insts[k].unit);
        if !self
            .view
            .replay(units.zip(&last.summaries), &last.glue, &inst.glue)
        {
            return None;
        }
        if !last.glue.is_empty() {
            self.glue_users.insert(id);
        }
        #[cfg(debug_assertions)]
        self.assert_replays(id, &last, before);
        Some(last)
    }

    /// `last`, instance `id`'s replayed check (`replay_last`), is what a check against `view`,
    /// the view it was replayed over, finds and reads, and leaves the drop-glue memo as the
    /// replay left it.
    #[cfg(debug_assertions)]
    fn assert_replays(&mut self, id: usize, last: &Entry, mut view: View<'p>) {
        let unit = self.insts[id].unit;
        let fresh = self.c.check_instance(unit, id, &mut view);
        let inst = &self.insts[id];
        let reads = &fresh.reads;
        let summaries = (reads.summaries.len() == last.summaries.len())
            && (reads.summaries.iter().zip(&last.summaries).zip(&inst.read)).all(|((r, l), &k)| {
                r.unit == self.insts[k].unit
                    && (r.used, r.part) == (l.used, l.part)
                    && if r.published {
                        l.sees(&r.summary)
                    } else {
                        !l.published && r.summary.identical(&l.summary)
                    }
            });
        let glue = (reads.glue.len() == last.glue.len())
            && (reads.glue.iter().zip(&last.glue)).all(|(r, l)| match (r, l) {
                (GlueRead::Cached(a, v), GlueRead::Cached(b, w)) => a == b && v == w,
                (GlueRead::Start(a), GlueRead::Start(b)) => a == b,
                (GlueRead::End(a, v), GlueRead::End(b, w)) => a == b && v == w,
                _ => false,
            });
        let reached = reads.reached.iter().map(|&u| UnitName::of(u));
        let name = &inst.name;
        assert!(
            fresh.summary.identical(&last.summary),
            "{name}: replayed summary"
        );
        assert_eq!(fresh.diags, last.diags, "{name}: replayed diagnostics");
        assert_eq!(fresh.residual, last.residual, "{name}: replayed residual");
        assert_eq!(fresh.literals, last.literals, "{name}: replayed literals");
        assert!(summaries, "{name}: replayed summary reads");
        assert!(
            glue,
            "{name}: replayed glue reads {:?} vs {:?}",
            reads.glue, last.glue
        );
        assert!(
            reached.eq(last.reached.iter().cloned()),
            "{name}: replayed reach {:?} vs {:?}",
            reads.reached,
            last.reached
        );
        assert!(view.same_glue(&self.view), "{name}: replayed glue state");
    }

    /// What instance `id`'s check leaves the driver, from the `units` it read (with whether it
    /// used each outside a ghost check), the units whose code it runs unread (`reached`) and
    /// whether it used the drop-glue memo: an instance for every unit, created in the order
    /// read and then reached, and the readers to queue when what they read changes. Returns the
    /// instances read, in order.
    fn settle(
        &mut self,
        id: usize,
        units: &[(Unit<'p>, bool)],
        reached: &[Unit<'p>],
        glue: bool,
    ) -> Vec<usize> {
        let mut read = Vec::with_capacity(units.len());
        for &(unit, used) in units {
            let k = match self.view.instance_of(unit) {
                Some(k) => k,
                None => self.found(unit),
            };
            if used {
                self.insts[k].callers.insert(id);
            }
            read.push(k);
        }
        for &unit in reached {
            // These callers read the committed interface, not the implementation. Unpublished
            // helpers, handlers and glue reached via summary reads still go through `units`.
            if self.embedded.is_some_and(|e| e.covers(unit)) {
                continue;
            }
            if self.view.instance_of(unit).is_none() {
                self.found(unit);
            }
        }
        // What a call of a function may run instead is read by no caller of it (R-Override).
        for &unit in units.iter().map(|(u, _)| u).chain(reached) {
            let Unit::Fn(f) = unit else { continue };
            let by: Vec<Unit<'p>> = self.c.idx.overrides_of(f).map(Unit::Fn).collect();
            for g in by {
                let known = self.embedded.is_some_and(|e| e.covers(g));
                if !known && self.view.instance_of(g).is_none() {
                    self.found(g);
                }
            }
        }
        if glue {
            self.glue_users.insert(id);
        }
        read
    }

    /// What the last check of each instance gave its literals: each unsuffixed one's width
    /// (R-IntLit) and each `dyn` one's capture types (R-Dyn).
    pub(in crate::check) fn literals(&self) -> Literals {
        let mut all = Literals::default();
        for e in self.insts.iter().filter_map(|i| i.last.as_ref()) {
            all.extend(&e.literals);
        }
        all
    }

    pub(in crate::check) fn certificates(&mut self, key: &str) -> Certificates {
        self.disk
            .take()
            .unwrap_or_default()
            .finish(&self.memo, key, &self.c)
    }

    /// What the run found (`Report`), the index it checked with and the probe it recorded into.
    pub(in crate::check) fn report(
        mut self,
        diags: Vec<Diag>,
    ) -> (Report, Index<'p>, Option<Box<probe::Probe<'p>>>) {
        let literals = self.literals();
        let rechecked = (self.ran.iter())
            .map(|&id| (*self.insts[id].name).clone())
            .collect();
        let summaries = (self.insts.into_iter())
            .filter_map(|i| Some(((*i.name).clone(), Summary(i.published?))))
            .collect();
        let divergence = self.c.idx.computed_divergence();
        if let Some(s) = &mut self.memo.skeleton {
            s.divergence = divergence.clone();
        }
        let report = Report {
            diags,
            interfaces: std::sync::OnceLock::new(),
            divergence,
            summaries,
            rechecked,
            reused: self.reused + self.replayed,
            literals,
            memo: self.memo,
        };
        let (idx, probe) = self.c.finish();
        (report, idx, probe)
    }
}

impl Ctx {}

impl Ctx {}

/// Leaves of the diagnostics that one expression lacks an impl (`Diag::lacks`) the nearest to it:
/// of `println(f"{x:?}")`'s, whose every call lacks `x`'s `Debug`, the hole's.
fn drop_repeated_wants(out: &mut Vec<Diag>) {
    let mut order: Vec<usize> = (0..out.len()).filter(|&i| out[i].lacks.is_some()).collect();
    order.sort_by_key(|&i| {
        let (d, n) = (&out[i], out[i].lacks.as_ref().map(|l| l.2));
        (n, d.span.hi - d.span.lo, i)
    });
    let mut told: Vec<usize> = Vec::new();
    let mut again = FxSet::default();
    for i in order {
        let nested =
            |a: Span, b: Span| (a.file, a.item) == (b.file, b.item) && a.lo <= b.lo && b.hi <= a.hi;
        let same = |&j: &usize| {
            let (a, b) = (&out[i], &out[j]);
            let (Some(x), Some(y)) = (&a.lacks, &b.lacks) else {
                return false;
            };
            (nested(a.span, b.span) || nested(b.span, a.span))
                && x.0 == y.0
                && Ty::same_up_to_regions(&x.1, &y.1)
        };
        if told.iter().any(same) {
            again.insert(i);
        } else {
            told.push(i);
        }
    }
    let mut i = 0;
    out.retain(|_| {
        i += 1;
        !again.contains(&(i - 1))
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A report's interfaces are rendered over the divergence call graph its check built, not a
    /// second one (`Index::with_parts`): a package member's check reads them every time.
    #[test]
    fn rendering_reuses_the_checks_divergence_call_graph() {
        let built = || crate::check::index::DIVERGENCES.with(|n| n.get());
        let src = "fn f() -> Int { 1 }\nfn main() -> Int { f() }";
        let an = crate::Analysis::new("t.w", src);
        let before = built();
        assert!(an.report().expect("parses").diags.is_empty());
        let checked = built();
        assert!(checked > before, "the check builds the call graph");
        assert!(!an.interfaces().expect("parses").is_empty());
        assert_eq!(built(), checked, "rendering built another call graph");
    }

    /// A round checks no instance that another queued one may still change (`hold_back`): along a
    /// chain of calls whose last function needs a `Panic` that halts, each caller is checked
    /// once, after its callee's bound settles. A cycle's instances do not wait for each other.
    #[test]
    fn a_need_climbs_a_chain_of_calls_in_one_check_each() {
        let checks = |last: &str| {
            let mut src = format!("struct Tx: linear {{}}\n{last}\n");
            for i in 1..40 {
                src += &format!("fn f{i}[p: Panic](i: Int) -> Int {{ f{}[p](i) }}\n", i - 1);
            }
            src += "fn main[p: Panic]() -> Int { f39[p](1) }";
            let prog = crate::Analysis::new("t.w", &src)
                .into_program()
                .expect("parses");
            let (d, diags) = Driver::check_program(&prog, None);
            assert!(diags.is_empty(), "{diags:?}");
            let top = d.view.instance_of(Unit::Fn("f39")).expect("f39");
            let bound = &d.summary(top).expect("checked").bounds[0];
            assert!(bound.satisfies(&halts()), "the need did not reach `f39`");
            d.ran.len()
        };
        let f0 = |rest: &str| {
            checks(&format!(
                "fn f0[p: Panic](i: Int) -> Int {{ let t = Tx {{}}; let v = if i > 9 {{ p.panic(\"x\") }} else {{ {rest} }}; discard t; v }}"
            ))
        };
        let chain = f0("i");
        assert_eq!(chain, 41, "checks of 41 functions");
        // `f0` closes the cycle: every function on it is due with its callee.
        assert!(f0("f39[p](i)") > chain);
    }

    /// A published summary's version is its place among the instance's distinct summaries, which
    /// `run`'s repeated-state stop compares: publishing a changed summary of `f` and then the first
    /// one again names each by the place it holds (found by the mutation pass, `publish`'s
    /// `vs.len() - 1`).
    #[test]
    fn a_published_summary_is_versioned_by_its_place() {
        let src = "fn f() -> Int { 1 }\nfn main() -> Int { f() }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (mut d, diags) = Driver::check_program(&prog, None);
        assert!(diags.is_empty());
        let id = d.view.instance_of(Unit::Fn("f")).expect("f's instance");
        let a = Arc::clone(d.summary(id).expect("checked"));
        let mut b = (*a).clone();
        b.migrates = fixed();
        let name = Arc::clone(&d.insts[id].name);
        for s in [Arc::new(b), a] {
            let entry = Entry::new(
                Arc::clone(&name),
                Reads::default(),
                Vec::new(),
                Arc::clone(&s),
                Vec::new(),
                Default::default(),
                Default::default(),
            );
            d.publish(vec![(id, Arc::new(entry))]);
            let v = d.version[id] as usize;
            assert!(
                d.versions[id].get(v).is_some_and(|w| **w == *s),
                "version {v}"
            );
        }
    }

    /// An instance queued again with every read it made reading the same replays its last check
    /// instead of running it (`replay_last`; under debug assertions each replay is compared with
    /// a check): drop glue's users are queued whenever the `get` atoms of a function a drop body
    /// calls change (`publish`). `f`, `g` and `h` are published a round apart, so `t` and `u`, which
    /// destroy a value whose glue calls neither, are queued again once that glue has settled:
    /// then `t` walks it again, and `u` reads it as it did.
    #[test]
    fn an_instance_whose_reads_are_unchanged_replays_its_last_check() {
        let src = "fn f() -> Unit { () }\n\
                   fn g() -> Unit { f() }\n\
                   fn h() -> Unit { g() }\n\
                   struct F: destruct { n: Int } drop { f() }\n\
                   struct G: destruct { n: Int } drop { g() }\n\
                   struct H: destruct { n: Int } drop { h() }\n\
                   struct B: destruct { n: Int } drop { () }\n\
                   fn t() -> Unit { let b = B { n: 1 }; destroy b }\n\
                   fn u() -> Unit { let b = B { n: 1 }; destroy b }\n\
                   fn main() -> Unit { t(); u() }\n";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (d, diags) = Driver::check_program(&prog, None);
        assert!(diags.is_empty(), "{diags:?}");
        let ran: Vec<String> = (d.ran.iter())
            .map(|&i| d.insts[i].name.to_string())
            .collect();
        assert!(d.replayed > 0, "{ran:?}");
    }

    /// A check whose rounds' checks run ahead on worker threads (`workers`) is the check on one
    /// thread, whichever checks the workers finish first: each example program checked on one
    /// thread and twice on four reports the same diagnostics, creates the same instances in the
    /// same order, publishes the same summaries and runs, replays and reuses the same checks. A
    /// check on one thread, or reusing every check of an earlier run, offers the workers none.
    #[test]
    fn a_check_on_several_threads_is_the_check_on_one() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/core");
        let (mut checked, mut adopted) = (0, 0);
        for f in std::fs::read_dir(dir).expect("examples/core") {
            let path = f.expect("an entry").path();
            if path.extension().is_none_or(|e| e != "w") {
                continue;
            }
            let src = std::fs::read_to_string(&path).expect("readable");
            let an = crate::Analysis::new("t.w", &src);
            let Ok(prog) = an.program() else { continue };
            let run = |threads, prev| {
                Driver::check_program_watched(prog, None, None, prev, None, None, threads)
            };
            let (one, want) = run(1, None);
            let at = path.display();
            let work = |d: &Driver| (d.offers, d.workers);
            assert_eq!(work(&one), (0, 0), "{at}: offers and workers on one thread");
            for _ in 0..2 {
                let (four, got) = run(4, None);
                assert_eq!(got, want, "{at}: diagnostics");
                let names = |d: &Driver| {
                    d.insts
                        .iter()
                        .map(|i| Arc::clone(&i.name))
                        .collect::<Vec<_>>()
                };
                assert_eq!(names(&four), names(&one), "{at}: instances");
                for (k, i) in one.insts.iter().enumerate() {
                    let same = match (four.summary(k), one.summary(k)) {
                        (Some(a), Some(b)) => a.identical(b),
                        (a, b) => a.is_none() && b.is_none(),
                    };
                    assert!(same, "{at}: {}'s summary", i.name);
                }
                let counts = |d: &Driver| (d.ran.clone(), d.replayed, d.reused);
                assert_eq!(
                    counts(&four),
                    counts(&one),
                    "{at}: checks run, replayed, reused"
                );
                adopted += four.adopted;
            }
            // A run reusing every check of an earlier one offers the workers none of them.
            let (again, got) = run(4, Some((Prior::Program(prog), one.memo.clone())));
            assert_eq!(got, want, "{at}: diagnostics reusing");
            assert_eq!(work(&again), (0, 0), "{at}: offers and workers reusing");
            checked += 1;
        }
        assert!(
            checked > 0 && adopted > 0,
            "{checked} examples, {adopted} checks adopted"
        );
    }

    /// Workers start only while two checks wait for each one started (`Pool::offer`), and a run
    /// with a probe checks on one thread (`run`): a program of one check, at two or four threads,
    /// offers it and starts no worker, and with a probe offers none.
    #[test]
    fn a_lone_check_starts_no_worker_and_a_probe_offers_none() {
        let prog = crate::Analysis::new("t.w", "fn main() -> Int { 1 }")
            .into_program()
            .expect("parses");
        let run = |probe, threads| {
            Driver::check_program_watched(&prog, probe, None, None, None, None, threads)
        };
        for threads in [2, 4] {
            let (d, diags) = run(None, threads);
            assert!(diags.is_empty(), "{diags:?}");
            let work = (d.insts.len(), d.offers, d.workers);
            assert_eq!(work, (1, 1, 0), "at {threads} threads");
        }
        let sites = Box::new(probe::Probe::Sites(probe::SiteProbe::default()));
        let (d, _) = run(Some(sites), 4);
        assert_eq!((d.offers, d.workers), (0, 0));
    }

    /// Rounds whose state repeats an earlier round's start over (`rounds`, `settle_bounds`):
    /// A-bound-rounds-settle-kernel's check starts over in the first round to repeat a state
    /// and ends, instead of running on (found by the mutation pass: `rounds`' `<` as `>`, a
    /// check that never ended). A later run reuses those made from the bounds it settled.
    #[test]
    fn rounds_that_repeat_a_state_start_over() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/corpus/accept/A-bound-rounds-settle-kernel.w");
        let src = std::fs::read_to_string(path).expect("readable");
        let prog = crate::Analysis::new("t.w", &src)
            .into_program()
            .expect("parses");
        let cancel = std::sync::atomic::AtomicBool::new(false);
        let progress = |p: Progress| assert!(p.round <= 12, "round {}", p.round);
        let watch = Watch {
            cancel: &cancel,
            progress: &progress,
        };
        let (d, diags) =
            Driver::check_program_watched(&prog, None, None, None, None, Some(watch), 1);
        assert!(diags.is_empty(), "{diags:?}");
        let id = d.view.instance_of(Unit::Handler("H0")).expect("`H0`");
        let settled = d.summary(id).expect("checked").bounds.clone();
        let prev = d.memo;
        let (d, diags) = Driver::check_program_watched(
            &prog,
            None,
            None,
            Some((Prior::Program(&prog), prev)),
            None,
            None,
            1,
        );
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(d.summary(id).expect("checked").bounds, settled);
        assert!(!d.memo.entries.is_empty() && d.ran.is_empty());
    }

    /// Under debug assertions an adopted check is compared with the driver's (`assert_adopted`):
    /// a worker's check that is the driver's passes, and one that differs from it in a summary
    /// read's use, in the summary it read or in its own summary fails.
    #[cfg(debug_assertions)]
    #[test]
    fn an_adopted_check_differing_from_the_drivers_fails_the_comparison() {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        /// Whether `main`'s check, with another `what` (or none), passes as a worker's adopted
        /// over the driver's view.
        fn adopted(d: &mut Driver<'_>, what: &str) -> bool {
            let unit = Unit::Fn("main");
            let id = d.view.instance_of(unit).expect("main's instance");
            let before = d.view.fork();
            let mut got = d.c.check_instance(unit, id, &mut d.view);
            let f = (got.reads.summaries.iter_mut())
                .find(|r| r.unit == Unit::Fn("f"))
                .expect("`f` read");
            match what {
                "use" => f.used ^= true,
                "summary read" => Arc::make_mut(&mut f.summary).migrates = fixed(),
                "summary" => got.summary.migrates = fixed(),
                _ => {}
            }
            catch_unwind(AssertUnwindSafe(|| {
                d.assert_adopted(id, unit, &got, before)
            }))
            .is_ok()
        }
        let src = "fn f(x: Int) -> Int { x +% 1 }\nfn main() -> Int { f(1) }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (mut d, diags) = Driver::check_program(&prog, None);
        assert!(diags.is_empty(), "{diags:?}");
        assert!(adopted(&mut d, "nothing"), "the driver's own check failed");
        for what in ["use", "summary read", "summary"] {
            assert!(!adopted(&mut d, what), "a check with another {what} passed");
        }
    }

    /// A program's check reaches into the prelude only where its units read it, so a trivial one
    /// checks `main` alone; the prelude's verdict is the same in every program, and checked whole
    /// it is clean (decision 834).
    #[test]
    fn the_prelude_is_checked_where_reached_and_clean_whole() {
        let prog = crate::Analysis::new("t.w", "fn main() -> Int { 1 }")
            .into_program()
            .expect("parses");
        let (lazy, diags) = Driver::check_program(&prog, None);
        assert!(diags.is_empty());
        let checked: Vec<&UnitName> = lazy.insts.iter().map(|i| &*i.name).collect();
        assert_eq!(checked, [&UnitName::Fn("main".into())]);
        let all: ItemSet = prog.items().map(|i| i.span().item).collect();
        let (whole, diags) =
            Driver::check_program_cancellable(&prog, None, Some(&all), None, None, None)
                .expect("uncancelled");
        let found: Vec<String> = diags
            .iter()
            .map(|d| format!("{:?} {}", d.rule, d.msg))
            .collect();
        assert!(found.is_empty(), "{found:#?}");
        let has = |u| whole.view.instance_of(u).is_some();
        assert!(prog.fns.iter().all(|f| has(Unit::Fn(&f.name))));
        assert!(prog.handlers.iter().all(|h| has(Unit::Handler(&h.name))));
    }

    /// A program's check reaches into a std module it loads only where its units read it: a
    /// program that loads `std::cmp` (and through it `std::buf`, its trait impls and derives) but
    /// installs none of its handlers checks `main` alone, whether std's bodies are loaded or read as
    /// headers; std's own check, as the entry, checks every unit of the module (decision 2440).
    #[test]
    fn std_units_are_checked_where_reached() {
        let src = "use std::cmp::{Order};\nfn main() -> Int { 1 }\n";
        for headers in [false, true] {
            let mode = crate::surface::LoadOptions {
                headers,
                library: false,
                imports: false,
                std: crate::surface::StdLoad::Reached,
                partial: crate::surface::Partial::Dropped,
                blessing: false,
            };
            let an = crate::Analysis::load("t.weir", src, &crate::surface::NoFiles, mode);
            let prog = an.program().expect("elaborates");
            let (d, diags) = Driver::check_program(prog, None);
            assert!(diags.is_empty());
            let checked: Vec<&UnitName> = d.insts.iter().map(|i| &*i.name).collect();
            assert_eq!(
                checked,
                [&UnitName::Fn("main".into())],
                "headers: {headers}"
            );
        }
        let lib = crate::surface::LoadOptions {
            headers: true,
            library: true,
            imports: false,
            std: crate::surface::StdLoad::Reached,
            partial: crate::surface::Partial::Dropped,
            blessing: false,
        };
        let path = format!("{}/cmp.weir", crate::stdlib::ROOT);
        let cmp = (crate::stdlib::FILES.iter())
            .find(|(p, _)| *p == "cmp.weir")
            .expect("std::cmp");
        let an = crate::Analysis::load(&path, cmp.1, &crate::surface::NoFiles, lib);
        let prog = an.program().expect("elaborates");
        let (d, diags) = Driver::check_program(prog, None);
        assert!(diags.is_empty());
        let has = |u| d.view.instance_of(u).is_some();
        let own = |s: Span| s.file == FileId::ENTRY;
        assert!(
            prog.handlers
                .iter()
                .filter(|h| own(h.span))
                .all(|h| has(Unit::Handler(&h.name)))
        );
        assert!(
            prog.fns
                .iter()
                .filter(|f| own(f.span))
                .all(|f| has(Unit::Fn(&f.name)))
        );
    }

    /// A declarations' check whose ghost checks memoise a drop glue (an owned struct's fields
    /// destroyed, `destroy_fields`) leaves that memo to the instance checks, and its replay
    /// leaves the same (found by the mutation pass: `restore_glue`, `glue_memo`, `same_glue`).
    #[test]
    fn a_replayed_declarations_check_leaves_its_drop_glue_memo() {
        let src = "struct Node: forget copy { key: Int }
struct G: destruct { k: Int } drop { event(\"g\") }
struct W: destruct { r: Ref[home] Node, g: G, t: Tracked }
fn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (first, _) = Driver::check_program(&prog, None);
        let memo = first.memo.decls.clone().expect("declarations checked");
        assert!(!memo.glue.is_empty(), "no drop glue memoised");
        let mut cold = Checker::new(Index::new(&prog), None, None);
        let mut cold_view = View::default();
        cold.check_declarations(&mut cold_view);
        let mut c = Checker::new(Index::new(&prog), None, None);
        let mut view = View::default();
        c.replay_declarations(memo, &mut view);
        assert!(view.same_glue(&cold_view));
        assert!(!View::default().same_glue(&cold_view));
    }

    /// Under debug assertions a replay is compared with a check (`assert_replays`): the check's
    /// own record passes, and one that differs from it in a summary read (its use, publication
    /// or summary) or a drop-glue read (a hit's value, a computed entry's value) fails.
    #[cfg(debug_assertions)]
    #[test]
    fn a_replay_differing_from_its_check_fails_the_comparison() {
        use crate::check::flow::GlueRegions;
        use std::panic::{AssertUnwindSafe, catch_unwind};
        /// Instance `id`'s check over a view publishing nothing, so that `f` is read as its top
        /// and `S`'s glue is computed, as a record, with the view it ran over.
        fn record<'p>(d: &mut Driver<'p>, id: usize) -> (Entry, View<'p>) {
            d.view = View::default();
            let before = d.view.fork();
            let unit = d.insts[id].unit;
            let check = d.c.check_instance(unit, id, &mut d.view);
            let names = (d.insts[id].read.iter())
                .map(|&k| Arc::clone(&d.insts[k].name))
                .collect();
            let e = Entry::new(
                Arc::clone(&d.insts[id].name),
                check.reads,
                names,
                Arc::new(check.summary),
                check.diags,
                check.residual,
                check.literals,
            );
            (e, before)
        }
        let src = "struct S: destruct {} drop { () }
fn f(x: Int) -> Int { x +% 1 }
fn main() -> Int { let a = S {}; destroy a; let b = S {}; destroy b; f(1) }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let (mut d, diags) = Driver::check_program(&prog, None);
        assert!(diags.is_empty(), "{diags:?}");
        let id = d
            .view
            .instance_of(Unit::Fn("main"))
            .expect("main's instance");
        let (e, before) = record(&mut d, id);
        let f = (e.summaries.iter())
            .position(|r| *r.unit == UnitName::Fn("f".into()) && !r.published)
            .expect("`f` read unpublished");
        let at = |want: fn(&GlueRead<String>) -> bool| {
            (e.glue.iter())
                .position(want)
                .unwrap_or_else(|| panic!("glue reads {:?}", e.glue))
        };
        let (hit, end) = (
            at(|g| matches!(g, GlueRead::Cached(_, Some(_)))),
            at(|g| matches!(g, GlueRead::End(..))),
        );
        let passed = catch_unwind(AssertUnwindSafe(|| d.assert_replays(id, &e, before)));
        assert!(passed.is_ok(), "the check's own record failed");
        let other = |v: &mut GlueRegions| {
            v.0.insert("forged".into());
        };
        for what in ["use", "publication", "summary", "glue hit", "glue entry"] {
            let (mut e, before) = record(&mut d, id);
            let read = &mut e.summaries[f];
            match what {
                "use" => read.used ^= true,
                "publication" => read.published = true,
                "summary" => Arc::make_mut(&mut read.summary).migrates = fixed(),
                _ => match &mut e.glue[if what == "glue hit" { hit } else { end }] {
                    GlueRead::Cached(_, Some(v)) | GlueRead::End(_, v) => other(v),
                    g => unreachable!("{g:?}"),
                },
            }
            let failed = catch_unwind(AssertUnwindSafe(|| d.assert_replays(id, &e, before)));
            assert!(failed.is_err(), "a replay with another {what} passed");
        }
    }
}
