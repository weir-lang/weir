//! What a `with` learns of its handler (R-WithFacts): its body instance's facts over Δ_inst and
//! the handled body (`WithFacts`), exported once and instantiated at each `with`, before its body
//! (`site_precheck`) and after it (`site_exit`).

use super::*;
use moves_body;

/// What one `with` supplies for its handler's facts: Δ_inst, its own instance (uid and level),
/// the regions it instantiates the handler's binders at, and, once the body is checked, the
/// handled body's effect past the `with` and its type.
pub(super) struct WithSite<'a> {
    pub(super) inst: &'a [CapInfo],
    pub(super) own: (Option<&'a CapInfo>, Level),
    pub(super) regions: &'a BTreeMap<String, String>,
    pub(super) body: Option<&'a Eff>,
    /// The answer-bound components the `with`'s type lacks, with their facts (`answer_lacks`).
    pub(super) answer: BTreeMap<IfaceStep, Fact>,
}

impl WithSite<'_> {
    /// Δ_inst capability `i`, or the own instance at `i = |Δ_inst|` once it exists.
    fn cap(&self, i: usize) -> Option<&CapInfo> {
        (self.inst.get(i)).or(self.own.0.filter(|_| i == self.inst.len()))
    }
}

/// What a handler's facts tell its `with` once the body is checked (`site_exit`): with
/// `Precheck`, everything a `with` learns of its clauses and `finally`.
pub(super) struct AtExit {
    /// ω_esc: what the clauses that run at the delimiter, and the bodies clauses resume, take
    /// at the `with`, its loans checked against the instances supplied.
    pub(super) esc: Eff,
    /// `finally`'s effect (its loans checked as `esc`'s), the region storage it writes and
    /// where it is; empty without a `finally`.
    pub(super) fin: Eff,
    pub(super) fin_puts: BTreeSet<Storage>,
    pub(super) fin_span: Span,
    /// Why the clauses or `finally` hold what the fields borrow across a migration point.
    pub(super) moves: Fact,
    /// Each field holding an owner that they hold across a migration point, with why.
    pub(super) held: Vec<(usize, Fact)>,
    /// The edges every `resume` in the clauses and `finally` admits (R-Envelope); `None` if
    /// none resumes.
    pub(super) admitted: Option<Edges>,
}

/// Region `r` renamed through `map`, kept where `map` has no entry.
pub(super) fn renamed(map: &BTreeMap<String, String>) -> impl Fn(&str) -> String + '_ {
    |r| map.get(r).cloned().unwrap_or_else(|| r.to_string())
}

impl<'p> Checker<'p> {
    /// The body instance's facts `f`, with Δ_inst `inst`, own instance `own` and allocator
    /// region `own_region`, in the terms `WithFacts` states them.
    pub(super) fn export_with_facts(
        &self,
        f: WithFacts,
        inst: &[CapInfo],
        own: usize,
        own_region: Option<&RegionId>,
    ) -> WithFacts {
        let n = inst.len();
        // Δ_inst capability `i` is uid `i`, the own instance uid `n` (`WithFacts`).
        let uid = |u: usize| {
            if u == own {
                Some(n)
            } else {
                inst.iter().position(|c| c.uid == u)
            }
        };
        let fact = |f: &Fact| -> Fact {
            (f.iter())
                .map(|c| match c {
                    Cause::Cap(u, x) => uid(*u).map_or(Cause::Fixed, |i| Cause::Cap(i, x.clone())),
                    Cause::Moves(u, v) => {
                        uid(*u).map_or(Cause::Fixed, |i| Cause::Moves(i, v.clone()))
                    }
                    Cause::Iface(_) | Cause::Fixed => c.clone(),
                })
                .collect()
        };
        let mut names: BTreeMap<String, String> = (self.scope.rparam_ids.iter())
            .map(|(slot, rid)| (rid.clone(), slot.clone()))
            .collect();
        if let Some(r) = own_region {
            names.insert(r.name().to_string(), SELF_REGION.to_string());
        }
        let region = renamed(&names);
        let r = Renaming {
            level: &|l| Some(l),
            uid: &uid,
            reach: None,
            region: &region,
            fact: &fact,
            loans: true,
            outer: None,
        };
        let facts_of = |m: &BTreeMap<String, Fact>| -> BTreeMap<String, Fact> {
            m.iter().map(|(op, f)| (op.clone(), fact(f))).collect()
        };
        WithFacts {
            own: (f.own.iter())
                .map(|e| e.as_ref().map(|e| e.rename(&r)))
                .collect(),
            holds_args: facts_of(&f.holds_args),
            pins_args: facts_of(&f.pins_args),
            aborts_args: facts_of(&f.aborts_args),
            results: f.results,
            fin_moves: fact(&f.fin_moves),
            holds_frames: (f.holds_frames.iter())
                .filter_map(|(&(u, nested), why)| Some(((uid(u)?, nested), fact(why))))
                .collect(),
            holds_aborts: (f.holds_aborts.iter())
                .filter_map(|(&u, why)| Some((uid(u)?, fact(why))))
                .collect(),
            puts: (f.puts.iter())
                .map(|(op, ps)| {
                    (
                        op.clone(),
                        ps.iter().map(|g| g.map_region(&region)).collect(),
                    )
                })
                .collect(),
            esc: f.esc.rename(&r),
            marks: f.marks.map_held(&fact),
            fin_marks: f.fin_marks.map_held(&fact),
            cancel_nests: f.cancel_nests,
            fin_fields: f.fin_fields,
            fin_caps: f.fin_caps,
            fin_span: f.fin_span,
            returned: f.returned,
            resumed: f.resumed,
            fin: (f.fin.as_ref()).map(|(e, resumed, puts)| {
                let puts = puts.iter().map(|g| g.map_region(&region)).collect();
                (e.rename(&r), *resumed, puts)
            }),
        }
    }

    /// Fact `f` of a handler's facts at `site`: a cause of Δ_inst capability `i` holds as a
    /// call's does (`supplied_cause`), a cause of the resume envelope or answer bound if the
    /// handled body or the `with`'s type has that property.
    pub(super) fn site_fact(&self, f: &Fact, site: &WithSite) -> Fact {
        let mut out = Fact::new();
        for c in f {
            match c {
                Cause::Iface(s) => match site.body {
                    Some(o) => out.extend(iface_fact(*s, o, &site.answer)),
                    None => {
                        out.insert(c.clone());
                    }
                },
                c => supplied_cause(c, &|i| site.cap(i), &mut out),
            }
        }
        out
    }

    /// Effect `e` of a handler's facts at `site`.
    pub(super) fn site_eff(&self, e: &Eff, site: &WithSite) -> Eff {
        let n = site.inst.len();
        let level = |l: Level| {
            (0..n)
                .find(|&i| l == Level::nth(i))
                .map(|i| site.inst[i].level)
                .or_else(|| (l == Level::nth(n)).then_some(site.own.1))
                .or_else(|| (l == OPAQUE || l == OUTER).then_some(l))
        };
        let uid = |u: usize| site.cap(u).map(|c| c.uid);
        // Entering parameter `i` enters the instance supplied for it and its Δ_inst.
        let reach = |u: usize| match site.cap(u) {
            Some(c) => (
                c.entered().collect(),
                c.loan_reach.iter().map(|(&z, f)| (z, f.clone())).collect(),
            ),
            None => (Vec::new(), Vec::new()),
        };
        let region = renamed(site.regions);
        let fact = |f: &Fact| self.site_fact(f, site);
        let mut out = e.rename(&Renaming {
            level: &level,
            uid: &uid,
            reach: Some(&reach),
            region: &region,
            fact: &fact,
            loans: false,
            outer: site.body,
        });
        // Entering a capability runs the backings the one supplied for it brings (`CapInfo::backs`,
        // as `enter_cap` adds them at a perform): a `finally` or clause allocating through a
        // Δ_inst region capability runs that owner's backing wherever it runs.
        for &u in &e.enters {
            if let Some(c) = site.cap(u) {
                out.backs.extend(c.backs.iter().copied());
            }
        }
        // An A edge through a Δ_inst capability runs the clause of the op it performs there, and
        // that clause, run inline, escapes from there too (`CapInfo::escapes`).
        for (i, c) in site.inst.iter().enumerate() {
            let l = Level::nth(i);
            if !e.aborts.contains(&l) || !out.aborts.contains(&c.level) {
                continue;
            }
            let why = e.aborts_why(|x| x == l);
            let mut ops = BTreeSet::new();
            let mut any = false;
            for cause in &why {
                match cause {
                    Cause::Cap(j, Narrowing::Kind(op, _)) if *j == i => {
                        ops.insert(op.as_str());
                    }
                    _ => any = true,
                }
            }
            c.escape_into((!any).then_some(&ops), &mut out);
        }
        out
    }

    /// What `h`'s facts tell a `with` before its body (`Precheck`), at `site`.
    pub(super) fn site_precheck(
        &self,
        h: &HandlerDecl,
        facts: &WithFacts,
        site: &WithSite,
    ) -> Precheck {
        let effs: Vec<Option<Eff>> = (facts.own.iter())
            .map(|e| e.as_ref().map(|e| self.site_eff(e, site)))
            .collect();
        let held = |m: &BTreeMap<String, Fact>| -> BTreeMap<String, Fact> {
            (m.iter())
                .map(|(op, f)| (op.clone(), self.site_fact(f, site)))
                .filter(|(_, f)| !f.is_empty())
                .collect()
        };
        let (holds, pins) = (held(&facts.holds_args), held(&facts.pins_args));
        let aborts = held(&facts.aborts_args);
        let fin_moves = self.site_fact(&facts.fin_moves, site);
        let migrates = !fin_moves.is_empty()
            || (h.clauses.iter().zip(&effs))
                .any(|(cl, e)| moves_body(cl) && e.as_ref().is_some_and(Eff::migrates));
        let rename = renamed(site.regions);
        let region = |g: &Storage| g.map_region(&rename);
        // Entering a Δ_inst capability writes what its clauses write (`CapInfo::puts`).
        let inst_puts = site.inst.iter().flat_map(|c| c.puts.iter().cloned());
        Precheck {
            pinned: holds
                .values()
                .chain(pins.values())
                .chain(aborts.values())
                .flatten()
                .cloned()
                .collect(),
            results: std::sync::Arc::clone(&facts.results),
            migrates,
            sched: effs.iter().flatten().any(|e| e.sched),
            effs,
            fin_moves,
            puts: (facts.puts.values().flatten().map(region))
                .chain(inst_puts)
                .collect(),
            op_puts: BTreeMap::new(),
            holds,
            pins,
            aborts,
            excess: Vec::new(),
        }
    }

    /// What `facts` tell a `with` of `handler` at `span` once its body is checked, at `site`
    /// (`AtExit`). Loans recorded on Δ_inst and the own instance are checked against the
    /// instances supplied, as a call's are (`site_loans`, R-Loan at the `with`).
    pub(super) fn site_exit(
        &mut self,
        ctx: &Ctx,
        facts: &WithFacts,
        site: &WithSite,
        handler: &str,
        span: Span,
    ) -> AtExit {
        let got: Vec<&CapInfo> = site.inst.iter().chain(site.own.0).collect();
        let checked = |me: &mut Self, e: &Eff| {
            let mut out = me.site_eff(e, site);
            out.loans = me.site_loans(ctx, &e.loans, &got, handler, span);
            out
        };
        let esc = checked(self, &facts.esc);
        let mut out = AtExit {
            esc,
            fin: Eff::default(),
            fin_puts: BTreeSet::new(),
            fin_span: Span::default(),
            moves: Fact::new(),
            held: Vec::new(),
            admitted: facts.resumed,
        };
        if let Some((e, resumed, puts)) = &facts.fin {
            out.fin = checked(self, e);
            out.fin_puts = (puts.iter())
                .map(|g| g.map_region(renamed(site.regions)))
                .collect();
            out.fin_span = facts.fin_span;
            if let Some(r) = resumed {
                out.admitted = Some(out.admitted.map_or(*r, |a| a.intersect(*r)));
            }
        }
        // A clause or `finally` handing an op of one Δ_inst capability a closure that may enter
        // another recorded the pair (`Eff::reenter_caps`): only this `with` knows which of them
        // it supplies one instance for, or one reaching the other (R-NoReentry clause 7).
        let fin = facts.fin.iter().map(|(e, ..)| e);
        let pairs: BTreeSet<(usize, usize)> = (std::iter::once(&facts.esc).chain(fin))
            .flat_map(|e| e.reenter_caps.iter().copied())
            .collect();
        for (x, u) in pairs {
            let (Some(gx), Some(gu)) = (site.inst.get(x), site.inst.get(u)) else {
                continue;
            };
            if gx.uid == gu.uid || gx.reach.contains_key(&gu.uid) {
                self.err(
                    Rule::NoReentry,
                    span,
                    format!("a clause or `finally` of `{handler}` hands a closure that may enter the capability supplied for its parameter {} to an op of the one supplied for parameter {}; the capabilities supplied make that clause re-enter itself", x + 1, u + 1),
                );
            }
        }
        // Or handing a suspending op code that takes edges to another of them (R-Envelope
        // clause 13).
        let fin = facts.fin.iter().map(|(e, ..)| e);
        let kept: BTreeSet<&Kept> = (std::iter::once(&facts.esc).chain(fin))
            .flat_map(|e| &e.kept)
            .collect();
        if !kept.is_empty() {
            let who = format!("a clause or `finally` of `{handler}`");
            let supplied = |i: usize| site.cap(i).cloned();
            let none = |_: &str| (None, Vec::new());
            let at = (who.as_str(), span);
            // `site_eff` renamed the records this `with`'s own caller must judge.
            let mut met = Eff::default();
            self.meet_kept(ctx, kept, supplied, none, at, &mut met);
        }
        let both = facts.marks.both(&facts.fin_marks);
        out.moves = self.site_fact(&both.fields.held_why(), site);
        out.held = (both.held_owners().into_iter())
            .map(|(i, why)| (i, self.site_fact(&why, site)))
            .filter(|(_, why)| !why.is_empty())
            .collect();
        out
    }
}

/// What a `with` learns of its handler's clauses before it checks the body.
pub(super) struct Precheck {
    /// Per op whose result or `&mut` parameters can hold a borrow: what they may borrow.
    pub(super) results: std::sync::Arc<BTreeMap<String, OpResult>>,
    /// A clause that runs while the body is suspended under it may migrate the task.
    pub(super) migrates: bool,
    /// Some clause may reach a scheduling point, where other tasks may run (R-Loan clause 7).
    pub(super) sched: bool,
    /// Per clause, its own effect (`None` for a clause of no op of the effect).
    pub(super) effs: Vec<Option<Eff>>,
    /// Some clause holds a borrow argument's referent across a migration, pins what its
    /// callback argument may not move, or may move the task on the path of an abort out of it
    /// (`op_migration`'s `holds_args`, `pins_args`, `aborts_args`): why those migration points
    /// move it (empty when none).
    pub(super) pinned: Fact,
    /// Why `finally` may move the task before it resumes a continuation the body parked
    /// (empty when it resumes none or never moves).
    pub(super) fin_moves: Fact,
    /// The regions whose storage some clause writes (R-Spawn).
    pub(super) puts: BTreeSet<Storage>,
    /// Per op, the regions whose storage its clause writes (`WithFacts::puts`).
    pub(super) op_puts: BTreeMap<String, BTreeSet<Storage>>,
    /// Per op whose clause holds a borrow argument's referent across a migration: its fact.
    pub(super) holds: BTreeMap<String, Fact>,
    /// Per op whose clause pins what its callback argument may not move: its fact.
    pub(super) pins: BTreeMap<String, Fact>,
    /// Per op whose clause may move the task on the path of an abort out of its callback
    /// argument: its fact.
    pub(super) aborts: BTreeMap<String, Fact>,
    /// R-HandOut clause 6: each clause that may hand out more than its op declares, with why.
    pub(super) excess: Vec<(Span, String)>,
}

/// Why the handled body `o` past its `with`, or the `with`'s type, has what step `s` of the
/// resume envelope or answer bound excludes (`answer`); empty when it does not. A `with`'s
/// own check of its body against what its clauses assume asks the same (`view_check`).
pub(super) fn iface_fact(s: IfaceStep, o: &Eff, answer: &BTreeMap<IfaceStep, Fact>) -> Fact {
    use IfaceStep::*;
    match s {
        ResumeWithout(e) => o.edges_why(e),
        ResumeNoMigrate | ResumePinned => o.strict_why(),
        ResumeTerminates => o.diverge_why(),
        AnswerDestruct | AnswerForget | AnswerCopy | AnswerPortable | AnswerQuiet => {
            answer.get(&s).cloned().unwrap_or_default()
        }
    }
}
