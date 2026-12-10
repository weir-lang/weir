//! Unseen code (core.md R-Unseen): code a point runs but cannot see, seen through its view, and
//! held, where it is known, to doing by itself only what that view admits.

use super::*;

/// What code may do to the task that runs it besides entering what it is handed: reach a
/// scheduling point (R-Loan clause 7), and move the task to another thread (R-Migrate).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Acts {
    pub(super) sched: bool,
    pub(super) moves: bool,
}

impl Acts {
    /// What a code unit with summary `sum` does by itself, by a fact over no capability
    /// parameter (`param_fact`): a handler it installs, a callee, glue it runs, or, for the
    /// scheduling point, a suspension on a parameter (`enter_cap` records that `Fixed`).
    pub(super) fn own(sum: &InstSummary) -> Acts {
        let own = |f: &Fact| f.contains(&Cause::Fixed);
        Acts {
            sched: own(&sum.sched),
            moves: own(&sum.migrates),
        }
    }

    /// What these acts do that `view` does not admit; `None` when nothing.
    pub(super) fn beyond(self, view: Acts) -> Option<Acts> {
        let rest = Acts {
            sched: self.sched && !view.sched,
            moves: self.moves && !view.moves,
        };
        (rest != Acts::default()).then_some(rest)
    }

    /// The acts as a diagnostic's "which may …" names them.
    pub(super) fn describe(self) -> &'static str {
        match (self.sched, self.moves) {
            (true, true) => "reach a scheduling point and move the task to another thread",
            (true, false) => "reach a scheduling point",
            (false, true) => "move the task to another thread",
            (false, false) => "do nothing",
        }
    }
}

/// Code a point runs but cannot see, by where what it does by itself is known (R-Unseen).
pub(super) enum Unseen<'c> {
    /// The closure a callback parameter is given: its caller supplies it and joins its effect
    /// there, so a summary leaves the call to it (`Eff::calls`, `LoanSite::Callback`).
    Callback(&'c str),
    /// Drop glue run at a type parameter, handed `pool`: each instantiation holds the glue to
    /// what the pool's capabilities may do (R-TypeBound clause 11).
    Glue(&'c [CapInfo]),
    /// A `dyn` box's body, or the body or task a `resume` or `cancel` drives: no type says
    /// whether it reaches a scheduling point, so its point is one; its literal (R-Dyn clause 4)
    /// or its resume envelope bounds how it moves the task.
    Opaque,
}

impl Unseen<'_> {
    /// What the point counts the code may do by itself, the bound it is held to where known.
    pub(super) fn view(&self) -> Acts {
        match self {
            Unseen::Callback(_) => Acts::default(),
            Unseen::Glue(pool) => Acts {
                sched: (pool.iter()).any(|c| c.sig.sched || c.sig.edges(false).s),
                moves: (pool.iter()).any(|c| c.sig.migrates),
            },
            Unseen::Opaque => Acts {
                sched: true,
                moves: false,
            },
        }
    }

    /// Adds to `e` what the point does by the view, each with its cause (R-Bound): the call
    /// left to the caller, a pool capability's scheduling point and migration (its S edges are
    /// its entry's, R-Call), or an opaque body's scheduling point.
    pub(super) fn run(&self, e: &mut Eff) {
        match self {
            Unseen::Callback(g) => {
                e.calls.insert(g.to_string());
            }
            Unseen::Glue(pool) => {
                for c in pool.iter() {
                    if c.sig.migrates {
                        e.migrate(c.cause(Narrowing::Attr(BoundAttr::Any)));
                    }
                    if c.sig.sched {
                        e.schedule(c.cause(Narrowing::Attr(BoundAttr::Quiet)));
                    }
                }
            }
            Unseen::Opaque => e.schedule(fixed()),
        }
    }
}
