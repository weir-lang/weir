//! The soundness oracle: a checker-accepted program must run every explored `coin()` path to
//! an outcome, and every step it takes must be an edge of its check's run-order graph
//! (`weir::conform`).

use std::collections::BTreeSet;

use weir::check::{Index, Report, Rule};
use weir::conform::{Node, Walk};
use weir::interp::{
    self, Exploration, ExploreBudget, Limits, Monitor, Obligation, StopReason, Stopped,
};
use weir::por::Reduction;
use weir::syntax::{ConstEval, Fault};

use crate::common::{caught, user};

/// Why a checker-accepted program is a soundness bug.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Failure {
    CheckerPanic(String),
    InterpPanic(String),
    Violation(Monitor),
    /// A checked program ran into a construct the interpreter finds ill-formed.
    IllFormed(String),
    /// Compile-time evaluation of a checked `const` initialiser tripped a monitor or ended
    /// ill-formed (R-Comptime clause 5: an internal error).
    Comptime(String),
    /// A checked run ran code where its check never checked it (`weir::conform`): the first
    /// such node's kind, and every miss.
    Unconformed(Node, String),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Failure::CheckerPanic(m) => write!(f, "checker panic: {m}"),
            Failure::InterpPanic(m) => write!(f, "interpreter panic: {m}"),
            Failure::Violation(m) => write!(f, "violation[{m}]"),
            Failure::IllFormed(w) => write!(f, "ill-formed: {w}"),
            Failure::Comptime(m) => write!(f, "compile-time: {m}"),
            Failure::Unconformed(_, m) => write!(f, "unconformed: {m}"),
        }
    }
}

/// The control-conformance oracle: the steps of `walk` outside the run-order graph of `an`'s
/// program (the check `check_explore` ran), as a failure.
fn unconformed(an: &weir::Analysis, walk: &Walk) -> Option<Failure> {
    let misses = match caught(|| an.run_graph().map(|g| walk.misses(g))) {
        Ok(Ok(misses)) => misses,
        Ok(Err(_)) => unreachable!("a checked program parsed"),
        Err(m) => return Some(Failure::CheckerPanic(m)),
    };
    let node = misses.first()?.node();
    let shown: Vec<String> = misses
        .iter()
        .map(|m| an.sources().show(m).to_string())
        .collect();
    Some(Failure::Unconformed(node, shown.join("\n")))
}

/// What checking a loaded program and exploring it found.
pub enum Oracle<'a> {
    /// The checker reported diagnostics.
    Rejected(&'a Report),
    /// The checker or interpreter panicked, or a checked `const` hit an internal error.
    Unsound(Failure),
    /// A checked run stopped at a violation or an ill-formed construct.
    Stopped {
        failure: Failure,
        coins: weir::coins::CoinPath,
        run: StopReason,
    },
    /// Every explored path ended (`stopped` is `None`).
    Explored(Box<Exploration>),
}

/// The oracle's core: checks `an` and, if the checker accepts it, runs `explore` on its checked
/// index, recording its walk, every step panic-guarded; an exploration that stops nowhere must
/// also conform (`unconformed`). `Err` is the program's parse failure. The check is the pass
/// that records the run-order graph (`Analysis::run_graph`): one check, not two, per program.
pub fn check_explore<'a>(
    an: &'a weir::Analysis,
    explore: impl FnOnce(&Index<'_>, &mut Walk) -> Exploration,
) -> Result<Oracle<'a>, &'a weir::Failure> {
    let report = match caught(|| an.run_graph().and_then(|_| an.report())) {
        Ok(r) => r?,
        Err(m) => return Ok(Oracle::Unsound(Failure::CheckerPanic(m))),
    };
    if !report.diags.is_empty() {
        // An initialiser that checked clean must evaluate without a violation.
        let internal = (an.program()?.consts.iter()).find_map(|c| match &c.eval {
            ConstEval::Failed(Some(s)) if s.fault == Fault::Checker => Some(s),
            ConstEval::Pending | ConstEval::Value(_) | ConstEval::Failed(_) => None,
        });
        return Ok(match internal {
            Some(s) => Oracle::Unsound(Failure::Comptime(s.msg.clone())),
            None => Oracle::Rejected(report),
        });
    }
    let index = an.accepted().expect("accepted");
    let mut walk = Walk::default();
    let mut ex = match caught(|| explore(&index, &mut walk)) {
        Ok(ex) => ex,
        Err(m) => return Ok(Oracle::Unsound(Failure::InterpPanic(m))),
    };
    Ok(match ex.stopped.take() {
        None => match unconformed(an, &walk) {
            Some(f) => Oracle::Unsound(f),
            None => Oracle::Explored(Box::new(ex)),
        },
        Some(Stopped { coins, reason: run }) => {
            let failure = match &run {
                StopReason::Violation(v) => Failure::Violation(v.monitor),
                StopReason::IllFormed(i) => Failure::IllFormed(i.what.clone()),
            };
            Oracle::Stopped {
                failure,
                coins,
                run,
            }
        }
    })
}

/// What the oracle concluded about one program.
pub enum Verdict {
    /// The set of rules the checker reported, each user-file diagnostic's rule with the byte
    /// its span starts at, and the monitor that fires when the program runs without the
    /// checker, if `judge` was asked to witness and one does.
    Rejected {
        rules: BTreeSet<Rule>,
        at: Vec<(Rule, u32)>,
        monitor: Option<Monitor>,
    },
    Outcome,
    Inconclusive,
    /// Every explored path ended in an outcome, but `MAX_PATHS` cut the exploration short.
    Truncated,
    Unsound(Failure),
}

/// A verdict with its human-readable evidence.
pub struct Judged {
    pub verdict: Verdict,
    /// The exploration's counts, or the failure with the run that shows it; a rejected
    /// program's diagnostics only when asked for (`Ask::diagnostics`).
    pub report: String,
    pub paths: usize,
}

/// What `judge` gathers beyond the verdict and its cheap evidence.
#[derive(Clone, Copy, Default)]
pub struct Ask {
    /// Runs a rejected program without the checker (small limits keep it cheap): the monitor
    /// that fires shows the rejection guarded a real dynamic property.
    pub witness: bool,
    /// Renders a rejected program's diagnostics into `Judged::report`.
    pub diagnostics: bool,
}

/// `coin()` paths explored per accepted program.
pub const MAX_PATHS: usize = 64;

/// Fuel per path. Generated loops run a handful of iterations; a path that needs more than this
/// diverges, and at the interpreter's default a debug build spent 0.6 s per such path.
const FUEL: u64 = 50_000;

/// The exploration `judge` runs on an accepted program: `MAX_PATHS` paths of `FUEL` each.
pub fn explore(idx: &Index<'_>, walk: &mut Walk) -> Exploration {
    let limits = Limits {
        fuel: FUEL,
        ..Limits::default()
    };
    interp::explore(
        idx,
        "main",
        limits,
        ExploreBudget::paths(MAX_PATHS),
        Reduction::None,
        Some(walk),
    )
}

/// Whether `run` broke an obligation of an `unsafe` block the user file wrote: a bug in that
/// code, not the checker's (core.md §8.20, and §8.24 *Whose obligation* for a `noalias` hit),
/// for a source of programs that may write any.
#[allow(dead_code)] // the sweep judges generated `unsafe` blocks too: they are the generator's
pub fn owes_user_unsafe(an: &weir::Analysis, run: &StopReason) -> bool {
    let user_unsafe = (an.program()).is_ok_and(|p| p.unsafes.iter().any(|s| user(*s)));
    user_unsafe && matches!(run, StopReason::Violation(v) if v.owes == Obligation::Unsafe)
}

/// Checks `src`, then explores its `coin()` paths.
pub fn judge(src: &str, ask: Ask) -> Result<Judged, String> {
    let unsound = |f: Failure| Judged {
        report: f.to_string(),
        verdict: Verdict::Unsound(f),
        paths: 0,
    };
    let an = match caught(|| weir::Analysis::new("generated.w", src)) {
        Ok(an) => an,
        Err(m) => return Ok(unsound(Failure::CheckerPanic(m))),
    };
    let sm = an.sources();
    let oracle = check_explore(&an, explore).map_err(|e| sm.show(e).to_string())?;
    Ok(match oracle {
        Oracle::Rejected(r) => Judged {
            report: match ask.diagnostics {
                true => (r.diags.iter())
                    .map(|d| format!("{}\n", sm.show(d)))
                    .collect(),
                false => String::new(),
            },
            verdict: Verdict::Rejected {
                rules: r.diags.iter().map(|d| d.rule).collect(),
                at: (r.diags.iter())
                    .filter(|d| user(d.span))
                    .map(|d| (d.rule, sm.offset(d.span)))
                    .collect(),
                monitor: match ask.witness {
                    true => unchecked_monitor(&an.unchecked_index().expect("parsed")),
                    false => None,
                },
            },
            paths: 0,
        },
        Oracle::Unsound(f) => unsound(f),
        Oracle::Stopped {
            failure,
            coins,
            run,
        } => Judged {
            report: format!("check: ok\n{}\ncoin: {}", sm.show(&run), coins),
            verdict: Verdict::Unsound(failure),
            paths: 0,
        },
        Oracle::Explored(ex) => Judged {
            report: format!(
                "check: ok\npaths: {}, exhaustive: {}, inconclusive: {}",
                ex.paths,
                ex.exhaustive(),
                ex.inconclusive
            ),
            verdict: if ex.inconclusive > 0 {
                Verdict::Inconclusive
            } else if !ex.exhaustive() {
                Verdict::Truncated
            } else {
                Verdict::Outcome
            },
            paths: ex.paths,
        },
    })
}

fn unchecked_monitor(idx: &Index<'_>) -> Option<Monitor> {
    let limits = Limits {
        fuel: 10_000,
        depth: 500,
        ..Limits::default()
    };
    match caught(|| {
        interp::explore(
            idx,
            "main",
            limits,
            ExploreBudget::paths(16),
            Reduction::None,
            None,
        )
    })
    .ok()?
    .stopped
    {
        Some(Stopped {
            reason: StopReason::Violation(v),
            ..
        }) => Some(v.monitor),
        _ => None,
    }
}
