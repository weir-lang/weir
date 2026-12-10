//! What an incremental check (`Analysis::reanalyse`) must share with a cold one, and the edit
//! driver comparing them, shared by `tests/incremental.rs`, its corpus-wide sweeps
//! (`tests/incremental/sweep.rs`) and the AFL text target.

use std::collections::{BTreeMap, BTreeSet};

use weir::Analysis;
use weir::check::{Diag, ItemInterface, Literals, Read, Report, Summary, UnitName};
use weir::syntax::Program;

/// The parts of a report the program determines: equal between a cold and an incremental check.
/// The literal widths too: a reused check gives its unit's (`Report::literals`).
pub struct Shown {
    pub diags: Vec<Diag>,
    interfaces: Vec<ItemInterface>,
    summaries: Vec<(UnitName, Summary)>,
    literals: Literals,
}

impl Shown {
    /// The shown parts of `r`, the report of `prog`.
    pub fn of(r: &Report, prog: &Program) -> Shown {
        Shown {
            diags: r.diags.clone(),
            interfaces: r.interfaces(prog).to_vec(),
            summaries: r.summaries.clone(),
            literals: r.literals.clone(),
        }
    }
}

/// How the incremental report `warm` of `prog` differs from the cold check `cold`, if it does.
pub fn same(cold: &Shown, warm: &Report, prog: &Program) -> Result<(), String> {
    if cold.diags != warm.diags {
        return Err(format!(
            "diagnostics differ:\n{:?}\n--- incremental:\n{:?}",
            cold.diags, warm.diags
        ));
    }
    if cold.interfaces != warm.interfaces(prog) {
        return Err(format!(
            "interfaces differ:\n{:?}\n--- incremental:\n{:?}",
            cold.interfaces,
            warm.interfaces(prog)
        ));
    }
    if let Some((c, w)) = (cold.summaries.iter().zip(&warm.summaries)).find(|(c, w)| c != w) {
        return Err(format!("summaries differ: {c:?}\n--- incremental:\n{w:?}"));
    }
    if cold.summaries.len() != warm.summaries.len() {
        return Err("instances differ".into());
    }
    if cold.literals != warm.literals {
        return Err(format!(
            "literal widths differ:\n{:?}\n--- incremental:\n{:?}",
            cold.literals, warm.literals
        ));
    }
    Ok(())
}

/// Function `n`'s unit.
pub fn func(n: &str) -> UnitName {
    UnitName::Fn(n.into())
}

/// What one edit's incremental check did.
#[derive(Default)]
pub struct Run {
    /// The instance checks run, once each.
    pub rechecked: BTreeSet<UnitName>,
    pub reused: usize,
    /// Every read edge of the run before the edit and of the incremental one (`Report::reads`).
    pub reads: BTreeMap<UnitName, BTreeSet<Read>>,
    /// The units whose declaration the edit changed (only bodies can, when a check was reused).
    pub edited: Vec<UnitName>,
    /// The units the incremental check has an instance of and the one before the edit had
    /// not: prelude units the edit first reaches (decision 834), with no check to reuse.
    pub reached: Vec<UnitName>,
    /// Whether the edit left the declarations outside bodies unchanged
    /// (`check::same_declarations`): then only edited bodies and their readers are checked
    /// again.
    pub same_declarations: bool,
    /// The cold analysis of the edited program, when the edit changed it.
    pub cold: Option<Analysis>,
}

impl Run {
    /// The cold check's diagnostics of the edited program.
    pub fn cold_diags(&self) -> &[Diag] {
        let cold = self
            .cold
            .as_ref()
            .expect("an edit that changed the program");
        &cold.report().expect("parses").diags
    }
}

/// `prev`, the analysis of `src`, checked, then edited to `edited` and checked again reusing
/// that check; the incremental report must equal a cold check of `edited`.
pub fn edit(prev: Analysis, name: &str, src: &str, edited: &str) -> Result<Run, String> {
    let (Ok(before), Ok(old)) = (prev.report(), prev.program()) else {
        return Err("the program before the edit does not parse".into());
    };
    let mut reads = before.reads(old);
    let had: BTreeSet<UnitName> = before.summaries.iter().map(|(u, _)| u.clone()).collect();
    // An unchanged program's cold check is the one before the edit.
    let cold_an = (edited != src).then(|| Analysis::new(name, edited));
    let cold = match &cold_an {
        Some(an) => an
            .report()
            .ok()
            .map(|r| Shown::of(r, an.program().expect("parses"))),
        None => Some(Shown::of(before, old)),
    };
    let old = old.clone();
    let next = (prev
        .reanalyse(
            name,
            edited,
            &weir::package::FsLoader,
            Default::default(),
            None,
        )
        .ok())
    .expect("uncancelled");
    match (next.report(), cold) {
        (Ok(warm), Some(cold)) => {
            let new = next.program().expect("parses");
            same(&cold, warm, new)?;
            let reached = (warm.summaries.iter())
                .map(|(u, _)| u)
                .filter(|u| !had.contains(u))
                .cloned()
                .collect();
            for (k, v) in warm.reads(new) {
                reads.entry(k).or_default().extend(v);
            }
            Ok(Run {
                rechecked: warm.rechecked.iter().cloned().collect(),
                reused: warm.reused,
                reads,
                edited: edited_units(&old, new),
                reached,
                same_declarations: weir::check::same_declarations(&old, new),
                cold: cold_an,
            })
        }
        (Err(_), None) => Ok(Run::default()),
        (Ok(_), None) | (Err(_), Some(_)) => Err("one analysis parses, the other not".into()),
    }
}

/// `edit` from a fresh analysis of `src`.
pub fn edit_cold(name: &str, src: &str, edited: &str) -> Result<Run, String> {
    edit(Analysis::new(name, src), name, src, edited)
}

/// `changed` and every instance that reads one of them, transitively (`Report::reads`).
/// A read of a drop body's ghost atoms from the round's memo reads every function: a change of
/// any function's `get` atoms clears the memo.
pub fn readers(
    reads: &BTreeMap<UnitName, BTreeSet<Read>>,
    changed: &[UnitName],
) -> BTreeSet<UnitName> {
    let ghost = (reads.values().flatten()).filter(|r| matches!(r, Read::Ghost(_)));
    let mut work: Vec<Read> = (changed.iter().cloned().map(Read::Unit))
        .chain(ghost.filter(|_| !changed.is_empty()).cloned())
        .collect();
    let mut out: BTreeSet<UnitName> = changed.iter().cloned().collect();
    while let Some(x) = work.pop() {
        for (r, read) in reads {
            if read.contains(&x) && out.insert(r.clone()) {
                work.push(Read::Unit(r.clone()));
            }
        }
    }
    out
}

/// `src` with `stmt` inserted right after the `{` of function `f`'s body.
pub fn insert_in(an: &Analysis, src: &str, f: &str, stmt: &str) -> String {
    let prog = an.program().expect("parses");
    let body = prog
        .fns
        .iter()
        .find(|d| d.name == f && super::user(d.span))
        .expect("the function")
        .body
        .span;
    let at = an.sources().offset(body) as usize + 1;
    format!("{}{stmt} {}", &src[..at], &src[at..])
}

/// The units whose declaration differs between `old` and `new` (only bodies can, when a check
/// was reused).
fn edited_units(old: &Program, new: &Program) -> Vec<UnitName> {
    let mut out = Vec::new();
    for (a, b) in old.fns.iter().zip(&new.fns) {
        if a != b {
            out.push(UnitName::Fn(b.name.clone()));
        }
    }
    for (a, b) in old.externs.iter().zip(&new.externs) {
        if a != b {
            out.push(UnitName::Extern(b.name.clone()));
        }
    }
    for (a, b) in old.handlers.iter().zip(&new.handlers) {
        if a != b {
            out.push(UnitName::Handler(b.name.clone()));
        }
    }
    for (a, b) in old.structs.iter().zip(&new.structs) {
        if a.drop != b.drop {
            out.push(UnitName::Drop(b.name.clone()));
        }
    }
    for (a, b) in old.consts.iter().zip(&new.consts) {
        if (a.span, &a.body) != (b.span, &b.body) {
            out.push(UnitName::Const(b.name.clone()));
        }
    }
    out
}
