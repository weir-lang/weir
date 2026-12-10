//! A sink only observes: on every corpus case, checked and unchecked, `run_path` with one returns
//! what it returns without, its choice steps replay the returned choices, and its last step is
//! the run's result (a violation's last step is the monitor that fired).

mod common;

use std::io::Write as _;

use weir::check::Index;
use weir::interp::{self, Limit, Limits, Monitor, Outcome, RunResult, StepKind};
use weir::syntax::SourceMap;

/// Forced choice prefixes tried per program.
const PREFIXES: &[&[bool]] = &[&[], &[true], &[false, true], &[true, true]];

/// How a run ended, owned so it outlives the step that reported it.
#[derive(Debug, PartialEq)]
enum End {
    Outcome(Outcome),
    Inconclusive(Limit),
    Violation(Monitor, String),
    IllFormed(String),
}

impl End {
    fn of_step(k: &StepKind<'_>) -> Option<End> {
        match *k {
            StepKind::Outcome(o) => Some(End::Outcome(o.clone())),
            StepKind::Inconclusive(l) => Some(End::Inconclusive(l)),
            StepKind::Violation { monitor, detail } => {
                Some(End::Violation(monitor, detail.to_string()))
            }
            StepKind::IllFormed(what) => Some(End::IllFormed(what.to_string())),
            StepKind::Enter(_)
            | StepKind::Return(_)
            | StepKind::Unwound(_)
            | StepKind::Perform { .. }
            | StepKind::Capture { .. }
            | StepKind::Resume { .. }
            | StepKind::Cancel { .. }
            | StepKind::Push { .. }
            | StepKind::Pop { .. }
            | StepKind::Abort { .. }
            | StepKind::Guard { .. }
            | StepKind::CleanupDone { .. }
            | StepKind::Caught { .. }
            | StepKind::Install { .. }
            | StepKind::Uninstall { .. }
            | StepKind::RegionNew { .. }
            | StepKind::RegionRelease { .. }
            | StepKind::Alloc { .. }
            | StepKind::Free { .. }
            | StepKind::Destroy { .. }
            | StepKind::Leak { .. }
            | StepKind::Unfreed { .. }
            | StepKind::Thread { .. }
            | StepKind::Choice { .. }
            | StepKind::Event { .. } => None,
        }
    }

    fn of_result(r: &RunResult) -> End {
        match r {
            RunResult::Outcome { outcome, .. } => End::Outcome(outcome.clone()),
            RunResult::Inconclusive { limit, .. } => End::Inconclusive(*limit),
            RunResult::Violation(v) => End::Violation(v.monitor, v.detail.clone()),
            RunResult::IllFormed(i) => End::IllFormed(i.what.clone()),
        }
    }
}

/// Compares a traced run against an untraced one; `Err` describes the first discrepancy.
fn same_run(
    sm: &SourceMap,
    idx: &Index<'_>,
    limits: Limits,
    forced: &[bool],
) -> Result<(), String> {
    // Runs are total (`RunResult::IllFormed`), so a panic, traced or not, fails the case.
    let made_only = interp::Forced::Made(forced);
    let plain = common::caught(|| interp::run_path(idx, "main", limits, made_only, None))?;
    let mut steps = 0u64;
    let mut choices = Vec::new();
    let mut last = None;
    let mut numbering = Ok(());
    let mut sink = |s: &interp::Step<'_>| {
        steps += 1;
        if s.n != steps && numbering.is_ok() {
            numbering = Err(format!("step {} numbered {}", steps, s.n));
        }
        // Formatting is part of the sink's contract: it must not panic on any step.
        let _ = write!(std::io::sink(), "{}", sm.show(s));
        if let StepKind::Choice { index, value, .. } = s.kind {
            choices.push((index, value));
        }
        last = End::of_step(&s.kind);
    };
    let traced =
        common::caught(|| interp::run_path(idx, "main", limits, made_only, Some(&mut sink)))?;
    if plain != traced {
        return Err(format!(
            "untraced {:?} / {}, traced {:?} / {}",
            plain.1,
            sm.show(&plain.0),
            traced.1,
            sm.show(&traced.0)
        ));
    }
    numbering?;
    let (result, made) = traced;
    let replayed: Vec<(usize, bool)> = made.iter().copied().enumerate().collect();
    if choices != replayed {
        return Err(format!(
            "choice steps {choices:?} do not replay choices {made:?}"
        ));
    }
    let want = End::of_result(&result);
    if last.as_ref() != Some(&want) {
        return Err(format!("last step {last:?}, result {want:?}"));
    }
    Ok(())
}

fn check_case(src: &str, accept: bool) -> Result<(), String> {
    let an = weir::Analysis::new("case.w", src);
    let sm = an.sources();
    let unchecked = an.unchecked_index().map_err(|e| sm.show(e).to_string())?;
    let small = Limits {
        fuel: 10_000,
        depth: 500,
        ..Limits::default()
    };
    for forced in PREFIXES {
        same_run(sm, &unchecked, small, forced)
            .map_err(|e| format!("unchecked {forced:?}: {e}"))?;
    }
    if accept {
        let diags = &an.report().expect("parsed").diags;
        if !diags.is_empty() {
            return Err(format!(
                "accept case does not check: {} diagnostics",
                diags.len()
            ));
        }
        let checked = an.accepted().expect("accepted");
        for forced in PREFIXES {
            same_run(sm, &checked, Limits::default(), forced)
                .map_err(|e| format!("checked {forced:?}: {e}"))?;
        }
    }
    Ok(())
}

#[test]
fn tracing_is_observation_only() {
    let cases = common::programs();
    assert!(!cases.is_empty(), "no corpus cases found");
    let failures: Vec<String> = common::par_map(&cases, |c| {
        check_case(&c.src, c.accept)
            .err()
            .map(|e| format!("{}: {e}", c.name))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
