//! `explain`: what the checker believed at one source line, recorded by a probe on the normal check.

use super::probe::Event;
use super::*;
use beliefs::render_summary;

/// What the checker believed at one line of the user file: per instance whose final pass checks
/// code there, the flow state at each statement, the facts of each expression, its R-Edge
/// points and callee summaries, and the diagnostics on the line. Ghost checks are omitted.
pub struct Explanation {
    /// The explained line of the user file.
    line: u32,
    /// What `check` reports for the program; empty when it is accepted.
    diags: Vec<Diag>,
    groups: Vec<Group>,
    exprs: Vec<TypedExpr>,
}

impl Explanation {
    /// What `check` reports for the program; empty when it is accepted.
    pub fn diags(&self) -> &[Diag] {
        &self.diags
    }

    /// Each expression the checks typed on the explained line, literals included, with its
    /// type, in check order.
    pub fn expr_types(&self) -> &[TypedExpr] {
        &self.exprs
    }
}

/// What `check` believes at `line` of user file `file` (a `.w` file, or a surface entry or
/// module file), and the diagnostics it reports; `sm` holds the file's text, which locates
/// the line. A file with no such line has no checked code there. `None` when `watch`'s cancel
/// becomes true during the check (`check::report`).
pub fn explain<'p>(
    prog: &'p Program,
    sm: &'p SourceMap,
    file: FileId,
    line: u32,
    watch: Option<Watch<'p>>,
) -> Option<Explanation> {
    probed(
        prog,
        sm,
        (sm.line(file, line), line),
        Records::Beliefs,
        watch,
    )
}

/// The types `check` gives the expressions starting in bytes `lo..=hi` of user file `file`, as
/// an explanation holding no beliefs (`expr_types` alone): one check types a range that
/// `explain` would check once a line for. `None` when `watch`'s cancel becomes true.
pub fn explain_types<'p>(
    prog: &'p Program,
    sm: &'p SourceMap,
    file: FileId,
    (lo, hi): (u32, u32),
    watch: Option<Watch<'p>>,
) -> Option<Explanation> {
    let line = sm
        .text(file)
        .map_or(0, |t| crate::syntax::loc_at(t, lo).line);
    let span = Span {
        file,
        item: crate::syntax::ItemId::FILE,
        lo,
        hi,
    };
    probed(prog, sm, (Some(span), line), Records::Types, watch)
}

/// The check of `prog` with a line probe over `bytes` (`None`: no checked code), numbered as
/// line `line`, recording what `records` says.
fn probed<'p>(
    prog: &'p Program,
    sm: &'p SourceMap,
    (bytes, line): (Option<Span>, u32),
    records: Records,
    watch: Option<Watch<'p>>,
) -> Option<Explanation> {
    let probe = Probe::Line(LineProbe {
        sm,
        line: bytes,
        records,
        stmts: Vec::new(),
        events: Vec::new(),
        decls: Vec::new(),
        passes: BTreeMap::new(),
    });
    let (d, diags) =
        Driver::check_program_cancellable(prog, Some(Box::new(probe)), None, None, None, watch)?;
    Some(d.explanation(line, diags))
}

struct Group {
    header: Vec<String>,
    events: Vec<Event>,
}

impl Driver<'_> {
    /// The instance context and verdict around the recorded events.
    fn explanation(self, line: u32, diags: Vec<Diag>) -> Explanation {
        let (idx, probe) = self.c.finish();
        let (view, insts) = (self.view, self.insts);
        let Some(Probe::Line(mut probe)) = probe.map(|p| *p) else {
            unreachable!("explain installs a line probe")
        };
        probe.decls.append(&mut probe.events);
        let resolve = |mut ev: Event| {
            if let Some((id, fname, used)) = ev.used.take() {
                let fin = view.summary(id);
                let note = if fin.map(|s| &**s) == Some(&*used) {
                    "the summary used is the callee's final one".to_string()
                } else {
                    let fin = match (fin, idx.callee(&fname)) {
                        (Some(s), Some(f)) => render_summary(f, s),
                        _ => "none".into(),
                    };
                    format!("STALE: the callee's final summary differs: {fin}")
                };
                ev.lines.push(note);
            }
            ev
        };
        let mut exprs = Vec::new();
        let mut shown = |events: Vec<Event>| -> Vec<Event> {
            (events.into_iter())
                .filter_map(|mut ev| {
                    exprs.extend(ev.expr.take());
                    (!ev.lines.is_empty()).then(|| resolve(ev))
                })
                .collect()
        };
        let mut groups = Vec::new();
        let decls = shown(std::mem::take(&mut probe.decls));
        if !decls.is_empty() {
            groups.push(Group {
                header: vec![
                    "outside any instance (declarations, `main`'s root, the rounds' fixpoint)"
                        .into(),
                ],
                events: decls,
            });
        }
        for (id, (n, events)) in std::mem::take(&mut probe.passes) {
            let events = shown(events);
            if events.is_empty() {
                continue;
            }
            let inst = &insts[id];
            let header = vec![
                format!("body instance #{id} {} (pass {n} of {n}, final)", inst.name),
                format!("declared at {}", probe.loc(inst.site)),
            ];
            groups.push(Group { header, events });
        }
        Explanation {
            line,
            diags,
            groups,
            exprs,
        }
    }
}

impl fmt::Display for Explanation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "explain line {}: each instance's final pass; ghost checks (muted drop-glue `get` atoms and clause prechecks, loop iterations before the fixpoint) omitted",
            self.line
        )?;
        match self.diags.len() {
            0 => writeln!(f, "verdict: accepted")?,
            n => writeln!(f, "verdict: rejected, {n} diagnostics")?,
        }
        if self.groups.is_empty() {
            writeln!(
                f,
                "nothing on line {} was checked: it holds no statement or expression of any code unit",
                self.line
            )?;
        }
        for g in &self.groups {
            for (i, h) in g.header.iter().enumerate() {
                let indent = if i == 0 { "" } else { "  " };
                writeln!(f, "{indent}{h}")?;
            }
            for ev in &g.events {
                let (first, rest) = ev.lines.split_first().expect("an event has a line");
                writeln!(f, "  {} {first}", ev.at)?;
                for l in rest {
                    writeln!(f, "      {l}")?;
                }
            }
        }
        Ok(())
    }
}
