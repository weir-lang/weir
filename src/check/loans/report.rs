//! Reporting an ended loan (R-Loan): one mistake, one report, at the first use of the loan
//! a write, a shared borrow or a use of its `&mut` ended, with its wording.

use super::*;

/// Whether `inner` lies in `outer`.
fn spans(outer: Span, inner: Span) -> bool {
    inner.file == outer.file && outer.lo <= inner.lo && inner.hi <= outer.hi
}

impl Checker<'_> {
    /// R-Loan: `who` (a local's label, an argument, a receiver), which got `o` at `site`,
    /// depends on dead generation `o` of a loan, which a write, a shared borrow or a use of the
    /// `&mut` it was taken through ended (`LoanEnd`); `false` when `o` is none. One mistake is
    /// one report, as rustc's E0502 and E0506 are, at the first use of the ended loan
    /// (`reported_loan`): a later use, through any holder, adds nothing, and a loan a reported
    /// use ended (`*m = 5` through an ended `m` ends `w = &n`) is that report's other borrow,
    /// whose later use it notes. `owned` is the type parameter inside whose values alone `who`
    /// holds the loan (`Checker::owned_path`), which a new report names (`err_owned`).
    pub(in crate::check) fn report_ended_loan(
        &mut self,
        ctx: &Ctx,
        (who, site): (&str, Option<Span>),
        o: usize,
        span: Span,
        owned: Option<(String, Span)>,
    ) -> bool {
        let Some(l) = ctx.ended_loan(o) else {
            return false;
        };
        let loan = &ctx.nodes.loans[&l];
        let key = ctx.loan_key(l);
        let base = ctx.declared(&loan.base);
        let report = |diag| LoanReport {
            uses: Vec::new(),
            diag,
            later: Some(loan.used_later()),
            base: base.clone(),
            path: loan.path.clone(),
        };
        if self.trial.is_none()
            && self.mute == 0
            && let Some((i, later)) = self.reported_loan(key, &base, &loan.path)
        {
            let mut blame = Blame::new();
            blame.extend(self.under.iter().cloned());
            let d = &mut self.diags[i];
            d.blame.push(blame);
            if later {
                d.notes.push(Note {
                    span,
                    msg: loan.used_later(),
                    surface: None,
                });
            }
            // One report for every use: it names a cause only where each use has that one.
            d.merge_owned(owned.as_ref());
            let first = d.span;
            let mut uses = (self.loan_reports.remove(&key)).map_or_else(Vec::new, |r| r.uses);
            if self.run_at.is_some_and(|run| spans(run, first)) {
                uses.push(span);
            }
            self.loan_reports
                .insert(key, LoanReport { uses, ..report(i) });
            return true;
        }
        let (msg, notes) = ctx.ended_loan_report((who, site), l);
        let report = report(0);
        if let Some(i) = self.err_owned((Rule::Loan, span), msg, (notes, Blame::new()), owned) {
            self.loan_reports
                .entry(key)
                .or_insert(LoanReport { diag: i, ..report });
        }
        true
    }

    /// R-Loan for a loan a closure's or `dyn` literal's exit left ended (`EndedAtExit`, `key`
    /// as `loan_key` gave it), reported where the literal is handed on. One mistake is one
    /// report here too: one already made of the same loan ended at the same point, by the
    /// literal's body or an earlier hand-off, takes this one's blame. The loan's nodes are the
    /// literal's own, so its report is found by `key` alone (`reported_loan`).
    pub(in crate::check) fn report_ended_at_exit(
        &mut self,
        key: (Span, Span),
        span: Span,
        (msg, notes): (String, Vec<Note>),
    ) {
        if self.trial.is_none()
            && self.mute == 0
            && let Some(i) = self.loan_reports.get(&key).map(|r| r.diag)
        {
            let mut blame = Blame::new();
            blame.extend(self.under.iter().cloned());
            self.diags[i].blame.push(blame);
            // The literal's use is no missing bound's (`err_owned` names none for it).
            self.diags[i].merge_owned(None);
            return;
        }
        if let Some(i) = self.err_blamed(Rule::Loan, span, msg, notes, Blame::new()) {
            self.loan_reports.entry(key).or_insert(LoanReport {
                uses: Vec::new(),
                diag: i,
                later: None,
                base: BTreeSet::new(),
                path: Vec::new(),
            });
        }
    }

    /// The R-Loan diagnostic a use of a loan of `base` at `path`, ended where `key` says,
    /// belongs to, if one was reported: that loan's own (`false`), or that of a use the loan's
    /// end lies on (its writer, `*m = 5`, `set(m)`, or `*m = 5` in the closure whose call that
    /// use is) of an ended loan of an overlapping place, whose other borrow this one is (`true`).
    fn reported_loan(
        &self,
        key: (Span, Span),
        base: &BTreeSet<Declared>,
        path: &[Step],
    ) -> Option<(usize, bool)> {
        if let Some(r) = self.loan_reports.get(&key) {
            return Some((r.diag, false));
        }
        let at = key.1;
        (self.loan_reports.values())
            .filter(|r| (r.uses.iter().chain([&self.diags[r.diag].span])).any(|&d| spans(at, d)))
            .filter(|r| !r.base.is_disjoint(base) && paths_meet(&r.path, path))
            .map(|r| r.diag)
            .min()
            .map(|i| (i, true))
    }

    /// Reports again the diagnostics `ds` a guard's check took out of `self.diags` at `mark`
    /// (`check_on_abort`, where no abort point ran the guard), after its guarded expression's:
    /// `held`, the loan reports that check made (the `loan_reports` entries at or past `mark`),
    /// are made again in their order, as `report_ended_loan` makes one, so a guard's use of a
    /// loan the guarded expression reported adds its blame there, and a use after the guard
    /// finds the guard's report (one mistake, one report, decision 7385). Any other diagnostic
    /// merges into an equal one reported since.
    pub(in crate::check) fn restore_diags(
        &mut self,
        ds: Vec<Diag>,
        mark: usize,
        mut held: Vec<((Span, Span), LoanReport)>,
    ) {
        held.sort_by_key(|&(key, ref r)| (r.diag, key));
        let mut held = held.into_iter().peekable();
        for (j, d) in ds.into_iter().enumerate() {
            let mut own = Vec::new();
            while let Some(h) = held.next_if(|(_, r)| r.diag == mark + j) {
                own.push(h);
            }
            let earlier = (own.iter())
                .find_map(|(key, r)| Some((self.reported_loan(*key, &r.base, &r.path)?, &r.later)));
            let cause = (d.owned.as_deref()).map(|o| (o.name.clone(), o.decl));
            let i = match earlier {
                Some(((i, later), note)) => {
                    let target = &mut self.diags[i];
                    if let (true, Some(msg)) = (later, note) {
                        target.notes.push(Note {
                            span: d.span,
                            msg: msg.clone(),
                            surface: None,
                        });
                    }
                    target.blame.extend(d.blame);
                    target.merge_owned(cause.as_ref());
                    i
                }
                None => {
                    let i = self.diags.len();
                    let first = *(self.seen.entry((d.rule, d.span, d.msg.clone()))).or_insert(i);
                    if first == i {
                        self.diags.push(d);
                    } else {
                        self.diags[first].blame.extend(d.blame);
                        self.diags[first].merge_owned(cause.as_ref());
                    }
                    first
                }
            };
            for (key, r) in own {
                self.loan_reports
                    .entry(key)
                    .or_insert(LoanReport { diag: i, ..r });
            }
        }
    }
}

impl Ctx {
    /// Each of the locals `ids` as every context names it.
    fn declared(&self, ids: &BTreeSet<usize>) -> BTreeSet<Declared> {
        (ids.iter())
            .map(|&x| (self.locals[x].label(), self.locals[x].decl))
            .collect()
    }

    /// The rule and wording for a dependency lost at node `o`: an ended loan is R-Loan's,
    /// anything else R-Escape's.
    pub(in crate::check) fn lost_rule(&self, o: usize) -> (Rule, String) {
        match self
            .ended_loan(o)
            .and_then(|l| Some((l, self.nodes.loans.get(&l)?)))
        {
            Some((l, loan)) => {
                let cause = (self.nodes.loan_ends.get(&l))
                    .map_or_else(|| "a later write".into(), |(c, ..)| c.cause());
                (
                    Rule::Loan,
                    format!("the loan {}, ended by {cause}", loan.named()),
                )
            }
            None => (Rule::Escape, self.locals[o].lost()),
        }
    }

    /// Ended loan `l`'s report key (`Checker::loan_reports`): where it was taken, where it ended.
    pub(in crate::check) fn loan_key(&self, l: usize) -> (Span, Span) {
        (self.nodes.loans[&l].span, self.loan_end(l).1)
    }

    /// What ended loan `l`, where, and at which re-point if only there.
    fn loan_end(&self, l: usize) -> LoanEnded {
        let span = self.nodes.loans[&l].span;
        (self.nodes.loan_ends.get(&l).cloned())
            .unwrap_or_else(|| (LoanEnd::Write("a later write".into()), span, None))
    }

    /// `report_ended_loan`'s message and notes for ended loan `l`, for a report made elsewhere
    /// too (`EndedAtExit`).
    pub(in crate::check) fn ended_loan_report(
        &self,
        (who, site): (&str, Option<Span>),
        l: usize,
    ) -> (String, Vec<Note>) {
        let loan = &self.nodes.loans[&l];
        let (end, mut at, given) = self.loan_end(l);
        let end = match end {
            // Met at a re-point alone, it is no loan taken through the value used.
            LoanEnd::Use(v) if given.is_some() => LoanEnd::Write(format!("the use of `{v}`")),
            end => end,
        };
        let what = &loan.what;
        let named = loan.named();
        let (msg, mut taken, mut ended) = match end {
            LoanEnd::Write(cause) => {
                let kind = if loan.excl { "exclusive" } else { "shared" };
                let msg = format!(
                    "{who} holds the {kind} loan {named}, ended by {cause}: while a borrow is live, nothing else borrows its place `&mut` or writes it"
                );
                (
                    msg,
                    "the loan is taken here".into(),
                    "and ended here".into(),
                )
            }
            // Pointed at the call, which the text writes, not at the receiver's borrow inside.
            LoanEnd::Receiver {
                call,
                recv,
                at: shown,
            } => {
                let kind = if loan.excl { "exclusive" } else { "shared" };
                let msg = format!(
                    "{who} holds the {kind} loan {named}, ended by the `&mut` borrow of `{recv}` that `{call}` takes: while a borrow is live, nothing else borrows its place `&mut` or writes it"
                );
                at = shown;
                let ended =
                    format!("`{call}` borrows its receiver `{recv}` `&mut` here, ending it");
                (msg, "the loan is taken here".into(), ended)
            }
            LoanEnd::Shared {
                borrow,
                place,
                call: Some(shown),
                ..
            } => {
                let msg = format!(
                    "{who} holds the exclusive borrow {named}, which the shared borrow of `{place}` that `{borrow}` takes ended: a shared borrow and a mutable one of the same place cannot both be used; call `{borrow}` after the last use of {who}, or read `{place}` through {who}"
                );
                at = shown;
                let ended = format!("`{borrow}` borrows its receiver `{place}` here, ending it");
                (msg, "the `&mut` borrow is taken here".into(), ended)
            }
            LoanEnd::Shared {
                borrow,
                place,
                call: None,
                closure,
            } => {
                let advice = match closure {
                    true => format!(
                        "the closure reads `{place}` wherever it is handed on; take the borrow inside the closure's body, or after the last use of the closure"
                    ),
                    false => format!(
                        "a shared borrow and a mutable one of the same place cannot both be used; take `{borrow}` after the last use of {who}, or read `{place}` through {who}"
                    ),
                };
                let msg = format!(
                    "{who} holds the {}, which the shared borrow `{borrow}` ended: {advice}",
                    match loan.recv {
                        Some(_) => format!("exclusive borrow {named}"),
                        None => format!("{named} borrow"),
                    }
                );
                let ended = format!("the shared borrow `{borrow}` is taken here, which ends it");
                (msg, "the `&mut` borrow is taken here".into(), ended)
            }
            LoanEnd::Behind {
                borrow,
                holder,
                shared,
                closure,
                via,
            } => {
                let kind = if loan.excl { "exclusive" } else { "shared" };
                // Taken through one of the `&mut`s the place holds, or a loan of what they
                // point to beside them.
                let how = match loan.via.is_disjoint(&via) {
                    false => format!("taken through the `&mut` that `{holder}` holds"),
                    true => format!("of what the `&mut` that `{holder}` holds points to"),
                };
                let by = if shared { "the shared borrow " } else { "" };
                let advice = match (closure, shared) {
                    (true, false) => "the closure may write through that `&mut` wherever it is handed on; take the borrow inside the closure's body, or after the last use of the closure".to_string(),
                    (true, true) => "the closure reads through that `&mut` wherever it is handed on; take the borrow inside the closure's body, or after the last use of the closure".to_string(),
                    (false, false) => format!("code `{borrow}` is handed to may write through that `&mut`; take the borrow after the last use of `{borrow}`, or through `{borrow}`"),
                    // A local holding the loan names a use to move past; a value that holds
                    // the shared borrow too (a literal, an argument) does not.
                    (false, true) if who.starts_with('`') => format!("a shared borrow and a mutable one of the same place cannot both be used; take `{borrow}` after the last use of {who}, or read through {who}"),
                    (false, true) => format!("`{borrow}` reaches what `{what}` lends; take `{borrow}` after the last use of `{what}`, or read through `{what}`"),
                };
                let msg = format!(
                    "{who} holds the {kind} loan {named}, {how}, which {by}`{borrow}` ended: {advice}"
                );
                let ended = match shared {
                    false => {
                        format!("`{borrow}` is taken here, which may write through `{holder}`")
                    }
                    true => format!("`{borrow}` is taken here, which reads through `{holder}`"),
                };
                (msg, "the loan is taken here".into(), ended)
            }
            // The use that ended it built the value `who` got the reborrow in (`S { a: &*m, m:
            // m }`): nothing can use `who` before that use.
            LoanEnd::Use(v)
                if site.is_some_and(|s| s.file == at.file && s.lo <= at.lo && at.hi <= s.hi) =>
            {
                let msg = format!(
                    "{who} holds the reborrow {named}, which the use of `{v}` ended as it moved `{v}` into {who}: a reborrow through an `&mut` is not used once that `&mut` is used again; take the reborrow through {who} after `{v}` is moved into it, or read through {who}"
                );
                let ended = format!("`{v}` is moved into {who} here");
                (msg, "the reborrow is taken here".into(), ended)
            }
            LoanEnd::Use(v) => {
                let msg = format!(
                    "{who} holds the reborrow {named}, which the use of `{v}` ended: a reborrow through an `&mut` is not used once that `&mut` is used again; use {who} before this use of `{v}`, or reborrow after it"
                );
                let ended = format!("`{v}` is used here");
                (msg, "the reborrow is taken here".into(), ended)
            }
        };
        if let Some(r) = loan.recv {
            taken = format!(
                "`{}` borrows its receiver `{}` here",
                r.call_text(what),
                r.recv_text(what)
            );
        }
        // Its own site ended it: the loop's next pass takes the loan again.
        if at == loan.taken_at() {
            ended.push_str(", on the loop's next pass");
        }
        let mut notes = vec![
            Note {
                span: loan.taken_at(),
                msg: taken,
                surface: None,
            },
            Note {
                span: at,
                msg: ended,
                surface: None,
            },
        ];
        notes.extend(given.map(|g| Note {
            span: g.at,
            msg: match &g.capture {
                Some(c) => format!(
                    "`{c}` may have been given `{}`, taken here, before the closure runs",
                    g.borrow
                ),
                None => format!(
                    "a path here leaves the borrow it goes through where `{}`, taken here, points",
                    g.borrow
                ),
            },
            surface: None,
        }));
        (msg, notes)
    }
}
