//! `weir interface`: each item's interface as stable text. A function's is its signature, the
//! bound of each capability parameter (declared for `pub`, inferred otherwise; R-Bound) and its
//! summary, inferred from its body; a handler's adds its answer bound, resume envelope and what
//! each `with` learns of its clauses and `finally` (`WithFacts`). Summary facts name the
//! components of the supplied capabilities they hold by.

use super::ifacetext::*;
use super::sigtext::*;
use super::*;
#[cfg(debug_assertions)]
use declared::below;

/// Record `k` of code handed to a suspending op (R-Envelope clause 13), its capabilities named
/// by `name`.
fn kept_line((who, u, op): &Kept, name: impl Fn(usize) -> String) -> String {
    let who = match who {
        Taker::Cap(x, by) => format!("code taking the edges of {}.{by}", name(*x)),
        Taker::Callback(g) => format!("callback {g}"),
    };
    format!("hands to {}.{op} {who}", name(*u))
}

/// The component of a handled body or a `with`'s type that a handler's fact holds by: the
/// resume envelope or answer bound wider than step `s` (`IfaceStep`).
fn iface_cause(s: IfaceStep) -> String {
    match s {
        IfaceStep::ResumeWithout(e) => format!("resume takes {e}"),
        IfaceStep::ResumeNoMigrate => "resume migrates".into(),
        IfaceStep::ResumePinned => "resume not pinned".into(),
        IfaceStep::ResumeTerminates => "resume diverges".into(),
        IfaceStep::AnswerDestruct => "answer linear".into(),
        IfaceStep::AnswerForget => "answer needs destruction".into(),
        IfaceStep::AnswerCopy => "answer not copy".into(),
        IfaceStep::AnswerPortable => "answer not portable".into(),
        IfaceStep::AnswerQuiet => "answer not quiet".into(),
    }
}

/// What an op result, the `with`'s value or a store may borrow (`OpResult`); empty for nothing.
fn op_result(r: &OpResult) -> String {
    let parts = [
        (r.state, "the state"),
        (r.deps, "what the fields borrow"),
        (r.frame, "the perform site's frame"),
        (r.inst, "the state of a capability it was given"),
        (r.args, "another argument"),
    ];
    list(parts.iter().filter(|p| p.0).map(|p| p.1))
}

/// Handler `h`'s facts for each `with` (`WithFacts`), one line per non-empty component, its
/// Δ_inst named by `caps` and its own instance `self`.
fn with_facts(h: &HandlerDecl, w: &WithFacts) -> Vec<String> {
    let caps = &h.caps;
    let n = caps.len();
    let name = |i: usize| match i {
        i if i == n => "self".to_string(),
        i => nth(caps.get(i).map(|c| c.name.as_str()), i),
    };
    let fact = |f: &Fact| render_fact(f, &name, Some(&iface_cause));
    let level = |l: Level| match (0..=n).find(|&i| l == Level::nth(i)) {
        Some(i) => name(i),
        None => l.to_string(),
    };
    let eff = |e: &Eff| eff(e, &name, &level, &fact);
    let mut out = Vec::new();
    for (c, e) in h.clauses.iter().zip(&w.own) {
        if let Some(e) = e.as_ref().map(eff).filter(|s| !s.is_empty()) {
            out.push(format!("clause {}: {e}", c.op));
        }
    }
    for (op, r) in w.results.iter() {
        let r = op_result(r);
        if !r.is_empty() {
            out.push(format!("op {op} result borrows {r}"));
        }
    }
    for (op, f) in &w.holds_args {
        out.push(format!(
            "op {op} holds its arguments across a migration: {}",
            fact(f)
        ));
    }
    for (op, f) in &w.pins_args {
        out.push(format!("op {op} pins its callback argument: {}", fact(f)));
    }
    for (op, f) in &w.aborts_args {
        out.push(format!(
            "op {op} moves its callback argument's abort: {}",
            fact(f)
        ));
    }
    let puts: BTreeSet<Storage> = w.puts.values().flatten().cloned().collect();
    if !puts.is_empty() {
        out.push(format!("clauses write regions {}", list(&puts)));
    }
    let esc = eff(&w.esc);
    if !esc.is_empty() {
        out.push(format!("clauses: {esc}"));
    }
    if let Some(e) = w.resumed {
        out.push(format!("clauses resume admitting {e}"));
    }
    let returned = op_result(&w.returned);
    if !returned.is_empty() {
        out.push(format!("with value borrows {returned}"));
    }
    if let Some((e, resumed, puts)) = &w.fin {
        let e = eff(e);
        if !e.is_empty() {
            out.push(format!("finally: {e}"));
        }
        if let Some(r) = resumed {
            out.push(format!("finally resumes admitting {r}"));
        }
        if !puts.is_empty() {
            out.push(format!("finally writes regions {}", list(puts)));
        }
    }
    if !w.fin_moves.is_empty() {
        out.push(format!(
            "finally migrates before a resume: {}",
            fact(&w.fin_moves)
        ));
    }
    for ((i, nested), why) in &w.holds_frames {
        let who = match nested {
            true => "a nested clause run holds",
            false => "clauses hold",
        };
        out.push(format!(
            "{who} the free of a frame chunk of {} across its move: {}",
            name(*i),
            fact(why)
        ));
    }
    for (i, why) in &w.holds_aborts {
        out.push(format!(
            "clauses carry an abort through {} across a move: {}",
            name(*i),
            fact(why)
        ));
    }
    out.extend(beside_lines(&w.beside_tasks, &|i| name(*i)));
    if w.cancel_nests.is_some() {
        out.push(
            "a clause cancels outside its tail position, with no `Alloc` for a nested frame"
                .to_string(),
        );
    }
    if !w.fin_fields.is_empty() {
        out.push(format!("finally reads fields {}", list(&w.fin_fields)));
    }
    if !w.fin_caps.is_empty() {
        out.push(format!("finally names {}", list(&w.fin_caps)));
    }
    let field = |i: &usize| h.fields[*i].name.as_str();
    let backed = |m: &StateMarks| -> Vec<String> {
        m.backed_owners()
            .iter()
            .map(|i| format!("`{}`", field(i)))
            .collect()
    };
    let clauses = backed(&w.marks);
    if !clauses.is_empty() {
        out.push(format!(
            "clauses enter the backing of {}",
            clauses.join(", ")
        ));
    }
    let fin = backed(&w.fin_marks);
    if !fin.is_empty() {
        out.push(format!("finally enters the backing of {}", fin.join(", ")));
    }
    let both = w.marks.both(&w.fin_marks);
    let held = both.fields.held_why();
    if !held.is_empty() {
        out.push(format!(
            "holds what its fields borrow across a migration: {}",
            fact(&held)
        ));
    }
    for (i, held) in both.held_owners() {
        out.push(format!(
            "holds `{}` across a migration: {}",
            field(&i),
            fact(&held)
        ));
    }
    if both.fields.beside.is_some() {
        out.push("reads what its fields borrow on another strand beside the body".to_string());
    }
    out
}

/// Effect `e` of a handler's facts as `; `-separated components, empty when it has none:
/// instances named by `name` (by index), levels by `level`, facts by `fact`.
fn eff(
    e: &Eff,
    name: &dyn Fn(usize) -> String,
    level: &dyn Fn(Level) -> String,
    fact: &dyn Fn(&Fact) -> String,
) -> String {
    let names = |us: &VecSet<usize>| list(us.iter().map(|u| name(*u)));
    let mut parts = Vec::new();
    for &l in &e.aborts {
        let why = e.aborts_why(|x| x == l);
        parts.push(format!("abort to {}: {}", level(l), fact(&why)));
    }
    for &l in &e.susp {
        let why = e.susp_why(|x| x == l);
        parts.push(format!("suspend to {}: {}", level(l), fact(&why)));
    }
    if e.strict {
        parts.push(format!("migrates: {}", fact(&e.strict_why())));
    }
    for &u in &e.resumes {
        parts.push(format!(
            "{} resumes elsewhere: {}",
            name(u),
            fact(&e.resumes_why(u))
        ));
    }
    if e.diverge {
        parts.push(format!("may diverge: {}", fact(&e.diverge_why())));
    }
    if e.sched {
        parts.push(format!("scheduling point: {}", fact(&e.sched_why())));
    }
    for &u in &e.held {
        parts.push(format!(
            "holds the loan of {} at a scheduling point: {}",
            name(u),
            fact(&e.held_why(u))
        ));
    }
    if !e.atoms.is_empty() {
        let atoms = e.atoms.iter().map(|(a, l)| match *l {
            OPAQUE => a.to_string(),
            l => format!("{a} of {}", level(l)),
        });
        parts.push(format!("row {}", row(atoms.collect::<BTreeSet<_>>())));
    }
    if !e.gets.is_empty() {
        parts.push(format!("reads regions {}", list(&e.gets)));
    }
    if !e.caps.is_empty() {
        parts.push(format!("uses {}", names(&e.caps)));
    }
    if !e.enters.is_empty() {
        parts.push(format!("enters {}", names(&e.enters)));
    }
    if !e.cleanup_on.is_empty() {
        parts.push(format!("cleanup suspends on {}", names(&e.cleanup_on)));
    }
    if !e.calls.is_empty() {
        parts.push(format!("calls {}", list(&e.calls)));
    }
    for (g, i, u) in &e.given {
        let to = u.map_or_else(|| MADE.to_string(), name);
        parts.push(format!("gives {g} {to} as #{i}"));
    }
    for k in &e.kept {
        parts.push(kept_line(k, name));
    }
    parts.extend(loan_lines(&e.loans, name));
    parts.join("; ")
}

/// The lines of the capabilities a unit enters and the callbacks it calls beside a task
/// (`BesideTasks`), each with what writes there.
fn beside_lines<'a>(
    beside: &'a BesideTasks,
    name: &'a dyn Fn(&usize) -> String,
) -> impl Iterator<Item = String> + 'a {
    beside.iter().map(move |(e, by)| {
        // The storage in the order of its text, as in the other lines that list some.
        let own: BTreeSet<String> = (by.iter())
            .filter_map(|w| match w {
                PutBy::Own(s) => Some(s.to_string()),
                _ => None,
            })
            .collect();
        let others = by.iter().filter_map(|w| match w {
            PutBy::Own(_) => None,
            PutBy::Cap(j) => Some(format!("{THROUGH}{}", name(j))),
            PutBy::Callback(g) => Some(format!("{CALLING}{g}")),
            PutBy::Backing => Some(format!("{THROUGH}{A_BACKING}")),
        });
        let entered = match e {
            Entered::Cap(i) => format!("{ENTERS}{}", name(i)),
            Entered::Callback(g) => format!("{CALLS}{g}"),
        };
        format!(
            "{entered}{BESIDE_TASKS}{}",
            list(own.into_iter().chain(others))
        )
    })
}

/// The lines of `loans`, instances named by `name` (by index).
fn loan_lines<'a>(
    l: &'a Loans,
    name: &'a dyn Fn(usize) -> String,
) -> impl Iterator<Item = String> + 'a {
    let loan = move |a: usize, h: Hold| {
        let of = match h.of {
            LoanOf::Receiver => RECEIVER,
            LoanOf::Lent | LoanOf::Reach => LOAN,
        };
        let excl = if h.any_mode { EXCLUSIVE } else { "" };
        format!("{of}{}{excl}", name(a))
    };
    let caps = (l.caps.iter()).map(move |&(a, b, h)| match h.of {
        LoanOf::Reach => format!("{}{OVER}{}", loan(a, h), name(b)),
        LoanOf::Lent | LoanOf::Receiver => {
            format!("{} where {} is entered", loan(a, h), name(b))
        }
    });
    let calls = (l.calls.iter()).map(move |(a, g, h)| format!("{} across {g}", loan(*a, *h)));
    caps.chain(calls)
}

impl Driver<'_> {
    /// Every item's interface as its body instance left it (`Checker::interfaces`), each
    /// function's checked to read back as printed (`Checker::reads_back`): the check's own
    /// rendering, which a debug build compares with the report's (`Report::interfaces`).
    #[cfg(debug_assertions)]
    pub(in crate::check) fn interfaces_read_back(&self) -> Vec<ItemInterface> {
        let units = (self.insts.iter().enumerate())
            .filter_map(|(id, i)| Some((i.unit, &**self.summary(id)?)));
        let out = self.c.interfaces(units);
        for i in &out {
            if let InterfaceItem::Fn(n) = &i.item {
                assert!(
                    self.c.reads_back(n, i),
                    "the interface of `{n}` reads back as printed:\n{i}"
                );
            }
        }
        out
    }
}

impl<'p> Checker<'p> {
    /// The interface of each of `units`, a check's body instances with their published
    /// summaries, sorted by header; the prelude's are left out. A header names its item by its
    /// Core W name, unique in the program, so the order is total and the program's own, never
    /// the order its items were lowered or checked in (decision 11041).
    fn interfaces<'s>(
        &self,
        units: impl Iterator<Item = (Unit<'p>, &'s InstSummary)>,
    ) -> Vec<ItemInterface> {
        let mut out: Vec<ItemInterface> = units
            .filter(|&(unit, _)| self.decl_span(unit).file != FileId::Prelude)
            .filter_map(|(unit, s)| self.item_interface(unit, s))
            .collect();
        out.sort_by(|a, b| a.header.cmp(&b.header));
        out
    }

    /// `interfaces` of `units` named as a report keeps them (`UnitName`), each resolved to this
    /// checker's program; one it does not declare has none.
    pub(in crate::check) fn interfaces_named<'s>(
        &self,
        units: impl Iterator<Item = (&'s UnitName, &'s InstSummary)>,
    ) -> Vec<ItemInterface> {
        self.interfaces(units.filter_map(|(name, s)| Some((name.resolve(&self.idx)?, s))))
    }
}

impl<'p> Checker<'p> {
    pub(in crate::check) fn item_interface(
        &self,
        unit: Unit<'p>,
        s: &InstSummary,
    ) -> Option<ItemInterface> {
        let item = |item, decl, header, public| ItemInterface {
            item,
            decl,
            header,
            public,
            lines: Vec::new(),
        };
        let (head, caps, params): (ItemInterface, &[CapParam], &[Param]) = match unit {
            Unit::Fn(n) => {
                let f = self.idx.fn_decl(n)?;
                let head = item(
                    InterfaceItem::Fn(n.to_string()),
                    f.span,
                    fn_header(f, &self.idx),
                    f.public,
                );
                (head, &f.caps, &f.params)
            }
            Unit::Handler(n) => {
                let h = self.idx.handler(n)?;
                let eff_args: Vec<Ty> = h.effect_args.iter().map(|(t, _)| t.clone()).collect();
                // `link` says user code cannot install it, `model` what the interpreter's root
                // installs in its place (W-Root clause 6).
                let root = h
                    .foreign
                    .map_or(String::new(), |f| format!(" {}", f.keyword()));
                let header = format!(
                    "handler {n}{}{} for {}{root}",
                    print::tparams(&h.tparams),
                    cap_list(&h.caps),
                    fmt_effect(&h.effect, &eff_args)
                );
                let head = item(InterfaceItem::Handler(n.to_string()), h.span, header, false);
                (head, &h.caps, &[])
            }
            Unit::Drop(n) => {
                let st = self.idx.struct_decl(n)?;
                let d = st.drop.as_ref()?;
                let header = format!(
                    "drop {n}{}{}",
                    print::tparams(&st.tparams),
                    cap_list(&d.caps)
                );
                let head = item(InterfaceItem::Drop(n.to_string()), st.span, header, false);
                (head, &d.caps, &[])
            }
            Unit::Extern(_) => return None,
            // Readers' checks read the value, not the initialiser, so the interface is the
            // value (systems.md §12.3); a changed one is R-Interface.
            Unit::Const(n) => {
                let c = self.idx.const_decl(n)?;
                let value = match &c.eval {
                    ConstEval::Value(v) => print::const_value(self.idx.program(), v),
                    ConstEval::Pending | ConstEval::Failed(_) => "{error}".into(),
                };
                let public = if c.public { "pub " } else { "" };
                let header = format!("{public}const {n}: {} = {value}", c.ty);
                return Some(item(
                    InterfaceItem::Const(n.to_string()),
                    c.span,
                    header,
                    c.public,
                ));
            }
        };
        let mut lines: Vec<Line> = Vec::new();
        let mut push = |part, text| lines.push(Line { part, text });
        for (p, b) in caps.iter().zip(&s.bounds) {
            let pub_fn = matches!(unit, Unit::Fn(_)) && head.public;
            let bound = self.render_bound(&cap_eff(p), &p.effect, b, pub_fn);
            push(Part::Bound, format!("bound {}: {bound}", p.name));
        }
        let name = |i: &usize| nth(caps.get(*i).map(|c| c.name.as_str()), *i);
        let param = |i: &usize| nth(params.get(*i).map(|p| p.name.as_str()), *i);
        // A call of a unit that may diverge, or perform ambient atoms, may too (the divergence
        // call graph; R-NoAmbient); this is the body's own, which a declared function's callers
        // do not read.
        let reach = self.idx.body_reach(unit);
        for l in ambient_lines(&reach.ambient) {
            push(Part::Fact, l);
        }
        if !s.migrates.is_empty() {
            push(Part::Fact, format!("migrates: {}", fact(&s.migrates, caps)));
        }
        if !s.aborts.is_empty() {
            push(Part::Fact, format!("aborts: {}", list(aborts(s, caps))));
        }
        if !s.pauses.is_empty() {
            push(Part::Fact, format!("pauses: {}", list(pauses(s, caps))));
        }
        if !s.sched.is_empty() {
            push(
                Part::Fact,
                format!("scheduling point: {}", fact(&s.sched, caps)),
            );
        }
        for (i, why) in &s.holds_loans {
            push(
                Part::Fact,
                format!(
                    "holds the loan of {} at a scheduling point: {}",
                    name(i),
                    fact(why, caps)
                ),
            );
        }
        for (i, why) in &s.holds_tokens {
            push(
                Part::Fact,
                format!(
                    "holds the token of {} across its migration: {}",
                    name(i),
                    fact(why, caps)
                ),
            );
        }
        for (i, why) in &s.holds_frames {
            push(
                Part::Fact,
                format!(
                    "holds the free of a frame chunk of {} across its move: {}",
                    name(i),
                    fact(why, caps)
                ),
            );
        }
        for (i, why) in &s.holds_aborts {
            push(
                Part::Fact,
                format!(
                    "carries an abort through {} across a move: {}",
                    name(i),
                    fact(why, caps)
                ),
            );
        }
        for l in beside_lines(&s.beside_tasks, &name) {
            push(Part::Fact, l);
        }
        for (i, why) in &s.holds_params {
            let what = match unit {
                Unit::Drop(_) => "what its fields borrow".to_string(),
                _ => param(i),
            };
            push(
                Part::Fact,
                format!("holds {what} across a migration: {}", fact(why, caps)),
            );
        }
        if !s.enters_backings.is_empty() {
            let ps = list(s.enters_backings.iter().map(param));
            push(Part::Fact, format!("{ENTERS_BACKINGS}{ps}"));
        }
        // A footprint that may change a shape there says so (R-Footprint clause 4).
        for (i, foot) in &s.writes {
            let shape = if s.moves.contains(i) {
                " and its shape"
            } else {
                ""
            };
            push(
                Part::Fact,
                format!("writes through {}: {}{shape}", param(i), foot.show()),
            );
        }
        // What a caller keeps borrowed after the call (R-Store clause 19).
        let returned = match unit {
            Unit::Fn(n) => {
                let f = self.idx.fn_decl(n)?;
                let (gains, returned) = self.told_stores(f, s);
                for (i, from) in &gains {
                    let from = match from {
                        Some(from) if from.is_empty() => continue,
                        Some(from) => list(from.iter().map(param)),
                        None => EVERYTHING.to_string(),
                    };
                    push(Part::Fact, format!("{STORES_IN}{}: {from}", param(i)));
                }
                returned
            }
            _ => None,
        };
        // Callers check an undeclared `drops` bound only for these (R-TypeBound clause 9).
        if !s.destroys.is_empty() {
            push(
                Part::Fact,
                format!("{DESTROYS_VALUES}{}", list(&s.destroys)),
            );
        }
        for (t, regions) in &s.stores {
            push(
                Part::Fact,
                format!("stores {t} in regions {}", list(regions)),
            );
        }
        // A canonical installation meets its trait row with these (R-Canon clause 11).
        for (t, caps) in &s.destroy_pools {
            push(
                Part::Fact,
                format!("destroyers of {t} hold only {{{}}}", list(caps)),
            );
        }
        for (i, cb) in s.callbacks.iter().enumerate().take(params.len()) {
            let Some(cb) = cb else { continue };
            let mut l = format!("callback {}: envelope edges {}", param(&i), cb.env);
            // Its own capability parameters, by the names its type writes.
            let theirs = declared::fn_caps(params.get(i));
            let own = |j: &usize| nth(theirs.get(*j).map(|c| c.name.as_str()), *j);
            if !cb.given.is_empty() {
                let to = (cb.given.iter()).map(|(j, k)| {
                    let to = k.as_ref().map_or_else(|| MADE.to_string(), name);
                    format!("{to} as {}", own(j))
                });
                l.push_str(&format!("; {GIVEN}{}", list(to)));
            }
            if !cb.given_puts.is_empty() {
                l.push_str(&format!("; {GIVEN_PUTS}{}", list(&cb.given_puts)));
            }
            let pinned: Fact = cb
                .pinned
                .iter()
                .flat_map(|(_, _, f)| f.iter().cloned())
                .collect();
            if !pinned.is_empty() {
                l.push_str(&format!("; pinned: {}", fact(&pinned, caps)));
            }
            if !cb.holds.is_empty() {
                l.push_str(&format!("; holds {}", list(cb.holds.iter().map(param))));
            }
            if cb.handed {
                l.push_str(&format!("; {HANDED}"));
            }
            if !cb.handed_of.is_empty() {
                l.push_str(&format!("; {HANDED_OF}{}", list(&cb.handed_of)));
            }
            if cb.locked {
                l.push_str(&format!("; {LOCKED}"));
            }
            if !cb.aborts_held.is_empty() {
                let f = fact(&cb.aborts_held, caps);
                l.push_str(&format!("; {ABORTS_HELD}{f}"));
            }
            if !cb.tasks.is_empty() {
                let cs = list(cb.tasks.iter().map(name));
                l.push_str(&format!("; {TASKS}{cs}"));
            }
            if cb.task_local {
                l.push_str(&format!("; {TASK_LOCAL}"));
            }
            if !cb.cleanup_on.is_empty() {
                let on = (cb.cleanup_on.iter()).map(|(j, k)| format!("{} as {}", name(k), own(j)));
                l.push_str(&format!("; {CLEANUP_ON}{}", list(on)));
            }
            if cb.in_cleanup {
                l.push_str(&format!("; {IN_CLEANUP}"));
            }
            if !cb.quiet.is_empty() {
                let on = list(cb.quiet.iter().map(own));
                l.push_str(&format!("; {QUIET}{on}"));
            }
            push(Part::Callback, l);
        }
        if !s.borrows_caps.is_empty() {
            push(
                Part::Fact,
                format!(
                    "result borrows the state of {}",
                    list(s.borrows_caps.iter().map(name))
                ),
            );
        }
        if !s.holds_caps.is_empty() {
            push(
                Part::Fact,
                format!(
                    "result holds the instance of {}",
                    list(s.holds_caps.iter().map(name))
                ),
            );
        }
        if let Some(returned) = returned {
            let of = match returned.is_empty() {
                true => NOTHING_HELD.to_string(),
                false => list(returned.iter().map(param)),
            };
            push(Part::Fact, format!("{HOLDS_BORROW}{of}"));
        }
        for k in &s.kept {
            push(Part::Fact, kept_line(k, |i| name(&i)));
        }
        if !s.cleanup_on.is_empty() {
            push(
                Part::Fact,
                format!(
                    "cleanup on an abort suspends on {}",
                    list(s.cleanup_on.iter().map(name))
                ),
            );
        }
        if !s.gets.is_empty() {
            push(Part::Fact, format!("reads regions {}", list(&s.gets)));
        }
        if !s.puts.is_empty() {
            push(Part::Fact, format!("writes regions {}", list(&s.puts)));
        }
        for l in loan_lines(&s.loans, &|i| name(&i)) {
            push(Part::Fact, l);
        }
        if let Some(hi) = &s.handler {
            push(
                Part::Handler,
                match &hi.answer {
                    Answer::Fixed(t, _) => format!("answer: {t}"),
                    Answer::Open(k) => {
                        let flags = [
                            (k.copy, " copy"),
                            (k.portable, " portable"),
                            (k.quiet, " quiet"),
                        ];
                        let flags: String = flags.iter().filter(|f| f.0).map(|f| f.1).collect();
                        format!("answer: R {}{flags}", k.destr)
                    }
                },
            );
            let m = if hi.resume.migrates { " migrates" } else { "" };
            let p = if hi.resume.pinned { " pinned" } else { "" };
            let t = if hi.resume.diverges {
                ""
            } else {
                " terminates"
            };
            push(
                Part::Handler,
                format!("resume: {}{m}{p}{t}", hi.resume.edges),
            );
            if let Unit::Handler(n) = unit
                && let Some(h) = self.idx.handler(n)
            {
                for l in with_facts(h, &hi.facts) {
                    push(Part::Handler, l);
                }
            }
        }
        Some(ItemInterface { lines, ..head })
    }

    /// Bound `b` on a capability `cap` (as written) of `effect` in Core W's bound syntax: the
    /// components narrower than the bound that admits every handler of the effect
    /// (`CapBound::top`). A `pub fn`'s (`pub_fn`) bound writes `cross` where it admits
    /// cross-thread dispatch: its `pub` default is `local`, and a reader's header takes `cross`
    /// back only where written (`header_sig`).
    fn render_bound(&self, cap: &str, effect: &str, b: &CapBound, pub_fn: bool) -> String {
        let base = self.effect_sig(effect, Vec::new());
        let s = b.assumed();
        let kinds: Vec<String> = (s.kinds.iter())
            .filter(|(op, k)| base.kinds.get(*op) != Some(*k))
            .map(|(op, k)| format!("{op}: {k}"))
            .collect();
        let mut out = cap.to_string();
        if !kinds.is_empty() {
            out.push_str(&format!(" {{ {} }}", kinds.join(", ")));
        }
        let top = CapBound::top(base);
        let any = b.satisfies(&Narrowing::Attr(BoundAttr::Any));
        for a in BoundAttr::ALL {
            // Dispatch is written apart (`cross`); `any` implies `unpinned`.
            let skip = match a {
                BoundAttr::Terminates | BoundAttr::Local => true,
                BoundAttr::Unpinned => any,
                _ => false,
            };
            if !skip && b.satisfies(&Narrowing::Attr(a)) && !top.satisfies(&Narrowing::Attr(a)) {
                out.push(' ');
                out.push_str(a.keyword());
            }
        }
        if pub_fn && !b.satisfies(&Narrowing::Attr(BoundAttr::Local)) {
            out.push_str(" cross");
        }
        if s.row.len() == 1 && s.row.contains(&Atom::terminates()) {
            out.push_str(" terminates");
        } else if !s.row.contains(&Atom::any()) {
            out.push_str(&format!(" row {}", row(&s.row)));
        }
        if !b.inside().is_empty() {
            out.push_str(&format!(" inside({})", list(b.inside())));
        }
        out
    }
    #[cfg(debug_assertions)]
    /// Whether function `name`'s printed interface `item` reads back to a summary that prints
    /// the same (`read_interface` is `item_interface`'s inverse; checked on every interface a
    /// debug build prints). A signature naming a parameter or capability twice (W-Name) is not
    /// read: it has no unambiguous reading.
    pub(in crate::check) fn reads_back(&self, name: &str, item: &ItemInterface) -> bool {
        let Some(f) = self.idx.fn_decl(name).filter(|f| distinct_names(f)) else {
            return true;
        };
        let lines: Vec<&str> = item.lines.iter().map(|l| l.text.as_str()).collect();
        let Ok(got) = self.read_interface(f, &lines) else {
            return false;
        };
        let keep = |l: &&ifacetext::Line| l.part != ifacetext::Part::Bound;
        let again = self.item_interface(Unit::Fn(&f.name), &got.summary);
        again.is_some_and(|a| {
            a.lines
                .iter()
                .filter(keep)
                .eq(item.lines.iter().filter(keep))
        }) && below(&got, &got)
    }
}

/// Whether `f` names each of its parameters and capabilities once.
#[cfg(debug_assertions)]
pub(in crate::check) fn distinct_names(f: &FnDecl) -> bool {
    let names: Vec<&str> = (f.caps.iter().map(|c| c.name.as_str()))
        .chain(f.params.iter().map(|p| p.name.as_str()))
        .collect();
    let set: HashSet<&str> = names.iter().copied().collect();
    set.len() == names.len()
}
