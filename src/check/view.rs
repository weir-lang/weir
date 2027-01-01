//! What the driver lends every instance check (`View`), the check's only inputs beside its unit
//! and the program's declarations (core.md §3.7, *Rounds*), and what the check read of it
//! (`Reads`): its memo key with them (`memo`).

use std::sync::Arc;

use super::*;
use droprow::DropRow;

/// What the driver lends every instance check: each unit's instance, the summaries the previous
/// round published, by instance (for drop glue, what the destroys that run it see), and the
/// round's memo of drop bodies' ghost atoms with the drop rows walked over it. The check records
/// what it reads in `reads`; the driver owns it between checks and changes it only between them.
#[derive(Default)]
pub(super) struct View<'p> {
    ids: FxMap<Unit<'p>, usize>,
    /// Per instance, the summary the previous round published.
    published: Vec<Option<Arc<InstSummary>>>,
    /// `get` atoms and region writes of drop bodies, memoised by struct; `None` while being
    /// computed. Forgotten when a function's `get` atoms change (`forget_glue`).
    glue: NameMap<'p, Option<GlueRegions>>,
    /// Drop rows (`Checker::drop_row`) walked since `glue` last changed, by type, with the glue
    /// whose regions each walk read (`drop_body_regions`), in order: a walk that met no type
    /// parameter and no glue still being checked read nothing else, so its row is every unit's,
    /// and every unit destroys values of the same few types at every scope end, each walk
    /// passing every declaration its type reaches. Forgotten wherever `glue` loses or replaces
    /// an entry (`forget_glue`, `restore_glue`, `replay`).
    drop_rows: FxMap<Ty, (DropRow<'p>, Vec<&'p StructDecl>)>,
    /// What each unit's bounds require from the start, whatever its body still needs
    /// (`Driver::settle_bounds`): empty until a round repeats an earlier one's state.
    pub(super) floors: Arc<Floors<'p>>,
    reads: Reads<'p>,
}

/// The constraints some units' inference starts from, by unit.
pub(super) type Floors<'p> = FxMap<Unit<'p>, Vec<Constraint>>;

/// What an instance check read beside its own unit and the program's declarations: its memo
/// key with them (`memo`).
#[derive(Default)]
pub(super) struct Reads<'p> {
    /// Each instance's summary, once, in first-read order (the order in which the driver
    /// creates the instances it names).
    pub(super) summaries: Vec<SummaryRead<Unit<'p>>>,
    at: FxMap<Unit<'p>, usize>,
    /// Units read but not instantiated yet, in order: the ids the driver will give them.
    fresh: Vec<Unit<'p>>,
    /// What the divergence call graph decides about each unit (`Index::reach`), once each.
    pub(super) diverges: Vec<(Unit<'p>, Reach)>,
    /// Whether each pair of units shares a cycle of the frame graph (`Index::same_cycle`), once
    /// each.
    pub(super) cycles: Vec<(Unit<'p>, Unit<'p>, bool)>,
    /// Every use of the drop-glue memo, in order.
    pub(super) glue: Vec<GlueRead<&'p str>>,
    /// Units whose code the check runs without reading their summary (a declared function's
    /// loaded body, whose callers read its entry), once each: each is checked, and no change
    /// of its summary checks this one again (decision 2440).
    pub(super) reached: Vec<Unit<'p>>,
    /// What the unit's bounds were settled at (`View::floors`): its inference started there.
    pub(super) floor: Vec<Constraint>,
}

impl<'p> Reads<'p> {
    /// A completed read trace goes straight to `settle`; it needs no lookup index.
    pub(super) fn replayed(
        summaries: Vec<SummaryRead<Unit<'p>>>,
        diverges: Vec<(Unit<'p>, Reach)>,
        cycles: Vec<(Unit<'p>, Unit<'p>, bool)>,
        glue: Vec<GlueRead<&'p str>>,
        reached: Vec<Unit<'p>>,
    ) -> Self {
        Self {
            summaries,
            diverges,
            cycles,
            glue,
            reached,
            ..Self::default()
        }
    }
}

/// Where a check reads more than one projection, record the whole summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Part {
    Whole,
    Pools,
    Lends,
}

/// A published summary an instance check read, of the unit `U` names.
#[derive(Clone, Debug)]
pub(super) struct SummaryRead<U> {
    pub(super) unit: U,
    pub(super) part: Part,
    /// Whether the summary was published; if not, `summary` is the unit's top.
    pub(super) published: bool,
    pub(super) summary: Arc<InstSummary>,
    /// Read outside a ghost check: a change of the unit's summary queues the reader again.
    pub(super) used: bool,
}

impl<U> SummaryRead<U> {
    pub(super) fn sees(&self, now: &Arc<InstSummary>) -> bool {
        match self.part {
            Part::Whole => {
                self.published && (Arc::ptr_eq(now, &self.summary) || now.identical(&self.summary))
            }
            Part::Pools => self.summary.pools() == now.pools(),
            Part::Lends => self.summary.lends() == now.lends(),
        }
    }

    /// The same read, of the unit `unit` names.
    pub(super) fn naming<V>(self, unit: V) -> SummaryRead<V> {
        let SummaryRead {
            part,
            published,
            summary,
            used,
            ..
        } = self;
        SummaryRead {
            unit,
            part,
            published,
            summary,
            used,
        }
    }
}

/// A use of the drop-glue memo (`View::glue`) for the struct named `N`: a hit, holding what it
/// found, or the start and end of a ghost check computing an entry.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum GlueRead<N> {
    Cached(N, Option<GlueRegions>),
    Start(N),
    End(N, GlueRegions),
}

impl<N> GlueRead<N> {
    /// The struct whose glue it uses.
    pub(super) fn name(&self) -> &N {
        match self {
            GlueRead::Cached(n, _) | GlueRead::Start(n) | GlueRead::End(n, _) => n,
        }
    }
}

/// A read of the driver's `View` a silent clause check makes, as a debug build logs it
/// (`Checker::note_quiet`): a summary, a unit's code run unread, a divergence or frame-cycle
/// answer, a drop body's glue computed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum QuietRead<'p> {
    Summary(Unit<'p>, view::Part),
    Reached(Unit<'p>),
    Reach(Unit<'p>),
    Cycle(Unit<'p>, Unit<'p>),
    GlueStart(&'p str),
}

/// The check's side: every read is recorded in `reads`.
impl<'p> View<'p> {
    /// The id of `unit`'s body instance: its own, or, if this check is the first to reach it,
    /// the one the driver gives it after the check, which creates the units read in the order
    /// read (`fresh`), then those reached (`Driver::settle`).
    #[inline]
    pub(super) fn id(&self, unit: Unit<'p>) -> usize {
        match self.ids.get(&unit) {
            Some(&id) => id,
            None => {
                let fresh = &self.reads.fresh;
                self.ids.len() + (fresh.iter().position(|u| *u == unit)).unwrap_or(fresh.len())
            }
        }
    }

    /// Instance `id`'s published summary; `None` until checked.
    #[inline]
    pub(super) fn summary(&self, id: usize) -> Option<&Arc<InstSummary>> {
        self.published.get(id)?.as_ref()
    }

    /// The summary of `unit`'s instance this check reads, with the instance's id: the one it
    /// read before, or the one the previous round published, recorded. `Err` holds the id of an
    /// instance not published yet, whose top the caller records (`read_top`). A read outside a
    /// ghost check (`used`) makes the check one the summary's changes check again.
    #[inline]
    pub(super) fn read(
        &mut self,
        unit: Unit<'p>,
        used: bool,
        part: Part,
    ) -> Result<(usize, Arc<InstSummary>), usize> {
        let id = self.id(unit);
        if let Some(&k) = self.reads.at.get(&unit) {
            let r = &mut self.reads.summaries[k];
            r.used |= used;
            if r.part != part {
                r.part = Part::Whole;
            }
            return Ok((id, Arc::clone(&r.summary)));
        }
        let Some(s) = self.summary(id) else {
            return Err(id);
        };
        let s = Arc::clone(s);
        self.note_read(unit, id, used, part, true, Arc::clone(&s));
        Ok((id, s))
    }

    /// `top`, read as instance `id`'s summary of `unit` where `read` found none published.
    pub(super) fn read_top(
        &mut self,
        unit: Unit<'p>,
        id: usize,
        used: bool,
        part: Part,
        top: InstSummary,
    ) -> (usize, Arc<InstSummary>) {
        let s = Arc::new(top);
        self.note_read(unit, id, used, part, false, Arc::clone(&s));
        (id, s)
    }

    fn note_read(
        &mut self,
        unit: Unit<'p>,
        id: usize,
        used: bool,
        part: Part,
        published: bool,
        summary: Arc<InstSummary>,
    ) {
        let reads = &mut self.reads;
        // Read here first (`at` has no entry), so not yet among the fresh units.
        if id >= self.ids.len() {
            reads.fresh.push(unit);
        }
        reads.at.insert(unit, reads.summaries.len());
        reads.summaries.push(SummaryRead {
            unit,
            part,
            published,
            summary,
            used,
        });
    }

    /// The summary of `unit` this check has already read (`read`), if it has.
    #[inline]
    pub(super) fn was_read(&self, unit: Unit<'p>) -> Option<&Arc<InstSummary>> {
        let reads = &self.reads;
        reads.at.get(&unit).map(|&k| &reads.summaries[k].summary)
    }

    /// The check runs `unit`'s code without reading its summary (`Reads::reached`).
    pub(super) fn reach(&mut self, unit: Unit<'p>) {
        if !self.reads.reached.contains(&unit) {
            self.reads.reached.push(unit);
        }
    }

    /// The divergence call graph decides `reach` about `unit` (`Index::reach`).
    pub(super) fn note_reach(&mut self, unit: Unit<'p>, reach: &Reach) {
        let read = &mut self.reads.diverges;
        if !read.iter().any(|(u, _)| *u == unit) {
            read.push((unit, reach.clone()));
        }
    }

    /// Whether `a` and `b` share a cycle of the frame graph (`Index::same_cycle`): `same`.
    pub(super) fn note_cycle(&mut self, (a, b): (Unit<'p>, Unit<'p>), same: bool) {
        let read = &mut self.reads.cycles;
        if !read.iter().any(|&(u, v, _)| (u, v) == (a, b)) {
            read.push((a, b, same));
        }
    }

    /// The check's inference started from `floor` (`floor`).
    pub(super) fn note_floor(&mut self, floor: Vec<Constraint>) {
        self.reads.floor = floor;
    }

    /// What the memo holds for struct `s`'s drop body, recorded as a hit: `None` when it holds
    /// nothing, `Some(None)` while it is being computed.
    #[inline]
    pub(super) fn glue(&mut self, s: &'p str) -> Option<Option<GlueRegions>> {
        let g = self.glue.get(s)?.clone();
        self.reads.glue.push(GlueRead::Cached(s, g.clone()));
        Some(g)
    }

    /// New ghost computations only add entries during an instance check.
    pub(super) fn glue_count(&self) -> usize {
        self.glue.len()
    }

    pub(super) fn glue_now(&self, s: &str) -> Option<Option<GlueRegions>> {
        self.glue.get(s).cloned()
    }

    /// Whether the memo holds struct `s`'s drop body computed, unrecorded: a drop row walk asks
    /// whether its row may be kept (`drop_rows`).
    #[inline]
    pub(super) fn glue_made(&self, s: &str) -> bool {
        matches!(self.glue.get(s), Some(Some(_)))
    }

    /// A ghost check of struct `s`'s drop body starts computing its memo entry.
    pub(super) fn glue_start(&mut self, s: &'p str) {
        self.glue.insert(s, None);
        self.reads.glue.push(GlueRead::Start(s));
    }

    /// The ghost check of struct `s`'s drop body ends with `g`.
    pub(super) fn glue_end(&mut self, s: &'p str, g: GlueRegions) {
        self.glue.insert(s, Some(g.clone()));
        self.reads.glue.push(GlueRead::End(s, g));
    }

    /// The drop row of `ty` a walk kept (`keep_drop_row`), with the glue reads its walk made
    /// made again, each now a hit.
    #[inline]
    pub(super) fn drop_row(&mut self, ty: &Ty) -> Option<DropRow<'p>> {
        let (dr, glue) = self.drop_rows.get(ty)?;
        for &s in glue {
            let g = self.glue.get(s.name.as_str()).cloned();
            let g = g.expect("a kept drop row's glue regions stay cached");
            self.reads.glue.push(GlueRead::Cached(&s.name, g));
        }
        Some(dr.clone())
    }

    /// Keeps `row`, `ty`'s drop row, whose walk read the regions of the glue of `glue`.
    pub(super) fn keep_drop_row(&mut self, ty: Ty, row: DropRow<'p>, glue: Vec<&'p StructDecl>) {
        self.drop_rows.insert(ty, (row, glue));
    }

    /// A check ends (the declarations' or an instance's): what it read, taken. The next check
    /// starts from nothing read; the drop rows stay, read again as each walk would read.
    pub(super) fn end(&mut self) -> Reads<'p> {
        std::mem::take(&mut self.reads)
    }
}

/// The driver's side, between checks.
impl<'p> View<'p> {
    /// The instance of `unit`, if it has one.
    pub(super) fn instance_of(&self, unit: Unit<'p>) -> Option<usize> {
        self.ids.get(&unit).copied()
    }

    /// A new instance of `unit`, which has none, with nothing published: the next id.
    pub(super) fn new_instance(&mut self, unit: Unit<'p>) -> usize {
        let id = self.published.len();
        self.ids.insert(unit, id);
        self.published.push(None);
        id
    }

    /// Every instance's published summary, by instance.
    pub(super) fn state(&self) -> Vec<Option<Arc<InstSummary>>> {
        self.published.clone()
    }

    /// Instance `id` publishes `summary`.
    pub(super) fn publish(&mut self, id: usize, summary: Arc<InstSummary>) {
        self.published[id] = Some(summary);
    }

    /// No instance has published a summary: the rounds start over.
    pub(super) fn unpublish(&mut self) {
        self.published.fill(None);
        self.forget_glue();
    }

    /// Forgets the drop-glue memo, and the drop rows walked over it: a ghost call's `get` atoms
    /// changed.
    pub(super) fn forget_glue(&mut self) {
        self.glue.clear();
        self.drop_rows.clear();
    }

    /// The drop-glue memo by struct name, in name order: what a declarations' check leaves the
    /// instance checks (`memo::DeclMemo`).
    pub(super) fn glue_memo(&self) -> Vec<(String, Option<GlueRegions>)> {
        let mut out: Vec<(String, Option<GlueRegions>)> = (self.glue.iter())
            .map(|(&s, g)| (s.to_string(), g.clone()))
            .collect();
        out.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        out
    }

    /// The drop-glue memo `glue_memo` gave, of `idx`'s program, which declares each struct.
    pub(super) fn restore_glue(&mut self, memo: &[(String, Option<GlueRegions>)], idx: &Index<'p>) {
        self.drop_rows.clear();
        self.glue.reserve(memo.len());
        for (s, g) in memo {
            let decl = idx.struct_decl(s).expect("a memoised glue's struct");
            self.glue.insert(decl.name.as_str(), g.clone());
        }
    }

    /// This view for another check of an instance, at the same state: its drop rows, which a
    /// walk reads again as it would read them, and its reads left behind. A worker thread checks
    /// over such a view (`units::workers`), and a replayed or adopted check is compared with a
    /// check over one under debug assertions (`Driver::replay_last`, `Driver::fresh_check`).
    pub(super) fn fork(&self) -> View<'p> {
        View {
            ids: self.ids.clone(),
            published: self.published.clone(),
            glue: self.glue.clone(),
            drop_rows: FxMap::default(),
            floors: Arc::clone(&self.floors),
            reads: Reads::default(),
        }
    }

    /// Whether `other` holds the same drop-glue memo: a replayed declarations' check left what
    /// a cold one leaves.
    #[cfg(any(test, debug_assertions))]
    pub(super) fn same_glue(&self, other: &View<'p>) -> bool {
        self.glue == other.glue
    }

    /// What `unit`'s inference starts from beside its own bounds (`Driver::settle_bounds`).
    pub(super) fn floor(&self, unit: Unit<'p>) -> &[Constraint] {
        self.floors.get(&unit).map_or(&[], Vec::as_slice)
    }

    /// Whether a check that read `summaries` (each of the unit given beside it) and used the
    /// drop-glue memo as `glue` (each use of the struct `names` gives at its place) would read
    /// the same now: each summary as published, the memo stepping through the same states. If
    /// so, the memo is left as that check left it, its drop rows forgotten if it changed.
    pub(super) fn replay<'r, U: 'r, N: 'r>(
        &mut self,
        summaries: impl IntoIterator<Item = (Unit<'p>, &'r SummaryRead<U>)>,
        glue: &[GlueRead<N>],
        names: &[&'p str],
    ) -> bool {
        if !self.sees(summaries) {
            return false;
        }
        // The entries the reads so far wrote, each as they left it, over the memo.
        let mut wrote: Vec<(&'p str, Option<&GlueRegions>)> = Vec::new();
        for (g, &name) in glue.iter().zip(names) {
            let now = match wrote.iter().rev().find(|(n, _)| *n == name) {
                Some(&(_, v)) => Some(v),
                None => self.glue.get(name).map(Option::as_ref),
            };
            match g {
                GlueRead::Cached(_, v) if now != Some(v.as_ref()) => return false,
                GlueRead::Start(_) if now.is_some() => return false,
                GlueRead::Cached(..) => {}
                GlueRead::Start(_) => wrote.push((name, None)),
                GlueRead::End(_, v) => wrote.push((name, Some(v))),
            }
        }
        if wrote.is_empty() {
            return true;
        }
        for (name, v) in wrote {
            self.glue.insert(name, v.cloned());
        }
        self.drop_rows.clear();
        true
    }

    /// Whether each of `summaries` (each read of the unit given beside it) reads the same now,
    /// as published: the part of `replay` the drop-glue memo plays no part in, the same all
    /// round.
    pub(super) fn sees<'r, U: 'r>(
        &self,
        summaries: impl IntoIterator<Item = (Unit<'p>, &'r SummaryRead<U>)>,
    ) -> bool {
        summaries.into_iter().all(|(unit, r)| {
            match self.instance_of(unit).and_then(|id| self.summary(id)) {
                Some(s) => r.sees(s),
                None => !r.published,
            }
        })
    }

    /// The driver's view made `s`'s entry `g` after this view was forked from it
    /// (`units::workers`): taken, its drop rows forgotten if it replaces another.
    pub(super) fn learn(&mut self, s: &'p str, g: GlueRegions) {
        let g = Some(g);
        if let Some(old) = self.glue.get(s) {
            if *old == g {
                return;
            }
            self.drop_rows.clear();
        }
        self.glue.insert(s, g);
    }

    /// Whether a check a worker thread ran this round over a fork of this view
    /// (`units::workers`), which read `reads`, would read the same now (`replay`): if so, it is
    /// the check one here would run, and the memo is left as it left it.
    pub(super) fn adopt(&mut self, reads: &Reads<'p>) -> bool {
        let units = reads.summaries.iter().map(|r| r.unit);
        let names: Vec<&'p str> = reads.glue.iter().map(|g| *g.name()).collect();
        self.replay(units.zip(&reads.summaries), &reads.glue, &names)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fork takes each drop-glue entry the driver's view made after it (`learn`, which a
    /// worker's view runs before each check, `units::workers`), and an entry learnt again with
    /// another value replaces the first: the fork's memo is then the driver's.
    #[test]
    fn a_fork_learns_the_drivers_glue_entries() {
        let regions = |get: &str| -> GlueRegions { ([get.to_string()].into(), BTreeSet::new()) };
        let made = |get| {
            let mut v = View::default();
            v.glue.insert("S", Some(regions(get)));
            v
        };
        let mut fork = View::default().fork();
        fork.learn("S", regions("a"));
        assert!(fork.same_glue(&made("a")), "the entry was not taken");
        fork.learn("S", regions("b"));
        assert!(fork.same_glue(&made("b")), "the entry was not replaced");
    }

    /// A unit's drop row of a type is walked once (`Checker::walked_drop_row`): asked again, it
    /// makes the glue read its walk made, now a cached one; a row whose walk reaches a type
    /// parameter reads the scope and is not kept; a type naming no declaration is not kept.
    #[test]
    fn a_drop_row_is_kept_and_its_glue_reads_made_again() {
        let src = "effect Log { tail op note(n: Int) -> Unit; }\nstruct D: destruct { id: Int } drop[l: Log] { l.note(self.id) }\nstruct W: destruct { d: D }\nstruct G<T>: destruct { t: T }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let mut c = Checker::new(Index::new(&prog), None, None);
        let w = Ty::Named("W".into(), None, Vec::new());
        let first = c.drop_row(&w);
        let read = c.view.reads.glue.len();
        let again = c.drop_row(&w);
        assert_eq!(c.view.drop_rows.len(), 1);
        let cached = GlueRead::Cached("D", c.view.glue.get("D").cloned().flatten());
        assert_eq!(c.view.reads.glue[read..], [cached]);
        assert!(matches!(
            &c.view.reads.glue[read..],
            [GlueRead::Cached(_, Some(_))]
        ));
        assert!(first.atoms == again.atoms && first.gets == again.gets);
        assert_eq!((first.glue.len(), again.glue.len()), (1, 1));
        c.drop_row(&Ty::Named("G".into(), None, vec![Ty::Param("T".into())]));
        c.drop_row(&Ty::Int);
        assert_eq!(c.view.drop_rows.len(), 1);
    }

    /// A kept drop row outlives the check that walked it, and goes with any change of the glue
    /// memo its walk read: kept past one, a row would hand on the glue's old regions.
    #[test]
    fn a_kept_row_outlives_its_check_and_goes_with_the_glue_memo() {
        let src = "effect Log { tail op note(n: Int) -> Unit; }\nstruct D: destruct { id: Int } drop[l: Log] { l.note(self.id) }\nstruct W: destruct { d: D }\nfn main() -> Int { 1 }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let mut c = Checker::new(Index::new(&prog), None, None);
        let w = Ty::Named("W".into(), None, Vec::new());
        let first = c.drop_row(&w);
        c.view.end();
        assert_eq!(c.view.drop_rows.len(), 1);
        let regions = |gets: &[&str]| -> GlueRegions {
            (
                gets.iter().map(|g| g.to_string()).collect(),
                BTreeSet::new(),
            )
        };
        let changed = vec![("D".to_string(), Some(regions(&["elsewhere"])))];
        for forget in 0..3 {
            c.drop_row(&w);
            assert_eq!(c.view.drop_rows.len(), 1);
            match forget {
                0 => c.view.restore_glue(&changed, &c.idx),
                1 => c.view.forget_glue(),
                _ => {
                    let reads = [GlueRead::Start("D"), GlueRead::End("D", regions(&["r"]))];
                    c.view.glue.remove("D");
                    let none = std::iter::empty::<(Unit<'_>, &SummaryRead<()>)>();
                    assert!(c.view.replay(none, &reads, &["D", "D"]));
                }
            }
            assert!(c.view.drop_rows.is_empty());
        }
        let again = c.drop_row(&w);
        assert_eq!(again.gets, BTreeSet::from(["r".to_string()]));
        assert_ne!(first.gets, again.gets);
    }

    /// A unit read before it has an instance gets the id the driver will give it: the next
    /// ones, in the order such units are first read (`Driver::settle`).
    #[test]
    fn units_read_before_their_instances_get_the_next_ids_in_read_order() {
        let prog = crate::Analysis::new("t.w", "fn main() -> Int { 1 }")
            .into_program()
            .expect("parses");
        let idx = Index::new(&prog);
        let mut v = View::default();
        let main = v.new_instance(Unit::Fn("main"));
        for (u, want) in [(Unit::Fn("a"), 1), (Unit::Fn("b"), 2)] {
            let Err(id) = v.read(u, true, Part::Whole) else {
                panic!("nothing is published")
            };
            assert_eq!(id, want);
            v.read_top(u, id, true, Part::Whole, optimistic(&idx, &[], Vec::new()));
        }
        let ids = [Unit::Fn("main"), Unit::Fn("a"), Unit::Fn("b")].map(|u| v.id(u));
        assert_eq!(ids, [main, 1, 2]);
    }

    /// A check that reads two projections of one summary (an installer's pools, a bound's
    /// lending) keys the whole summary: a change outside the projection it read first is not
    /// replayed.
    #[test]
    fn two_projections_read_of_one_summary_key_the_whole() {
        let prog = crate::Analysis::new("t.w", "fn main() -> Int { 1 }")
            .into_program()
            .expect("parses");
        let idx = Index::new(&prog);
        let mut first = optimistic(&idx, &[], Vec::new());
        first.handler = Some(HandlerIface {
            answer: Answer::Open(ANSWER_TOP),
            resume: ResumeEnv::TOP,
            facts: Default::default(),
        });
        let mut lending = first.clone();
        let facts = Arc::make_mut(&mut lending.handler.as_mut().expect("a handler").facts);
        Arc::make_mut(&mut facts.results)
            .entry("op".into())
            .or_default()
            .state = true;
        assert!(lending.pools() == first.pools() && lending.lends() != first.lends());
        let h = Unit::Handler("H");
        let mut v = View::default();
        let id = v.new_instance(h);
        v.publish(id, Arc::new(first));
        for part in [Part::Pools, Part::Lends] {
            assert!(v.read(h, true, part).is_ok());
        }
        let reads = v.end();
        let none: &[GlueRead<&str>] = &[];
        let now = |v: &mut View<'_>| v.replay([(h, &reads.summaries[0])], none, &[]);
        assert!(now(&mut v));
        v.publish(id, Arc::new(lending));
        assert!(!now(&mut v));
    }

    /// Whether two units share a cycle of the frame graph is read once a pair, its answer in the
    /// memo key.
    #[test]
    fn a_cycle_read_is_recorded_once() {
        let mut v = View::default();
        let (f, g) = (Unit::Fn("f"), Unit::Fn("g"));
        v.note_cycle((f, g), true);
        v.note_cycle((g, f), false);
        v.note_cycle((f, g), true);
        let want = [(f, g, true), (g, f, false)];
        assert_eq!(v.end().cycles, want);
    }

    /// A drop body's memo entry is made only once its ghost check has ended, and a kept drop
    /// row is what a later walk of its type gets.
    #[test]
    fn glue_is_made_at_its_end_and_a_kept_row_is_found() {
        let mut v = View::default();
        assert!(!v.glue_made("D"));
        v.glue_start("D");
        assert!(!v.glue_made("D"));
        v.glue_end("D", GlueRegions::default());
        assert!(v.glue_made("D"));
        let w = Ty::Named("W".into(), None, Vec::new());
        assert!(v.drop_row(&w).is_none());
        let row = DropRow {
            unseen: true,
            ..DropRow::default()
        };
        v.keep_drop_row(w.clone(), row, Vec::new());
        assert!(v.drop_row(&w).is_some_and(|r| r.unseen));
    }
}
