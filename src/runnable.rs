//! Which `#[test]`s `weir test` runs around a program's errors (docs/commands.md "weir test"): a
//! test runs only when no error is the program's and none lies in the body of an item its reach
//! names. The reach is `ConstGraph::run_reach`: every item a check of the test's declaration and
//! body reads, transitively, through calls, `with`s, `canon` installations (every `canon`
//! declaration of the trait), types (a struct's drop body with it) and `const`s, a variable
//! naming an item only where no local binds it. A check reads nothing of an item outside that
//! reach, so an error there leaves the test's own check, and so its run's monitors, as an
//! accepted program's. An error in a declaration (a signature, a type, an effect, a trait, a
//! `canon`) is the program's, as one at no item is, and so is any declaration the elaboration
//! removed: what is left may resolve a name to another item than the program as written does.

use std::borrow::Cow;

use crate::Analysis;
use crate::Failure;
use crate::check::{ConstGraph, Index, ItemSet};
use crate::diagnostics::{Code, Diagnostic, Location};
use crate::surface::Removed;
use crate::syntax::{FileId, ItemId, ItemRef, Loc, Program, SourceMap, Span};

/// Where an error keeps tests from running.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// Every test: the error lies in no item's body (a declaration's, a package's, one at no
    /// item).
    Program,
    /// The tests whose reach names this item.
    Item(ItemId),
}

/// One error at its site; `cause` numbers the error among a program's (`Around::cause`), and an
/// error may stand at several sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    pub site: Site,
    pub cause: usize,
}

/// How a test meets the fault that blocks it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Through {
    /// The fault is the program's.
    Program,
    /// The fault lies in the test itself.
    Itself,
    /// The fault lies in an item the test reaches.
    Item(ItemId),
}

/// What keeps a test from running: the first fault its reach meets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blocked {
    pub cause: usize,
    pub through: Through,
}

/// Whether a test runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Runs,
    NotRun(Blocked),
}

/// Per test, by its item: blocked by the first of `faults`, in their order, that is the
/// program's or lies in an item `reach` of the test holds, else it runs. `reach` is asked once
/// per test at most, and never while a program fault comes first.
pub fn partition(
    tests: &[ItemId],
    faults: &[Fault],
    reach: impl Fn(ItemId) -> ItemSet,
) -> Vec<Verdict> {
    let verdict = |t: ItemId| {
        let mut reached: Option<ItemSet> = None;
        for f in faults {
            let through = match f.site {
                Site::Program => Through::Program,
                Site::Item(i) if !reached.get_or_insert_with(|| reach(t)).contains(&i) => continue,
                Site::Item(i) if i == t => Through::Itself,
                Site::Item(i) => Through::Item(i),
            };
            return Verdict::NotRun(Blocked {
                cause: f.cause,
                through,
            });
        }
        Verdict::Runs
    };
    tests.iter().map(|&t| verdict(t)).collect()
}

/// What a fault's line names.
pub enum Cause {
    /// A printed error: its rule and where it starts.
    Error { code: Code, at: String },
    /// The errors left a function without its body, though none lies in it: it reads a removed
    /// `const`, whose initialiser reaches a body left out.
    BodyLeftOut,
    /// The errors removed declarations, by a cascade where none of their own lies in them.
    Removed,
}

/// A test the elaboration removed: its path as printed, and what keeps it from running.
pub struct RemovedTest {
    pub path: String,
    pub at: Span,
    pub blocked: Blocked,
}

/// A program with errors whose Core W holds every test it did not remove: what its runs read,
/// its faults, and the tests it removed.
pub struct Around<'a> {
    index: Index<'a>,
    graph: ConstGraph<'a>,
    faults: Vec<Fault>,
    causes: Vec<Cause>,
    removed: Vec<RemovedTest>,
}

impl<'a> Around<'a> {
    /// What a test's run reads: name resolution and the check's literal widths, of every
    /// instance checked whatever the verdict (`Report::literals`).
    pub fn index(&self) -> &Index<'a> {
        &self.index
    }

    /// Per test, by its item, whether it runs.
    pub fn verdicts(&self, tests: &[ItemId]) -> Vec<Verdict> {
        partition(tests, &self.faults, |t| self.graph.run_reach(t))
    }

    pub fn cause(&self, cause: usize) -> &Cause {
        &self.causes[cause]
    }

    /// The tests the elaboration removed, in program order.
    pub fn removed_tests(&self) -> &[RemovedTest] {
        &self.removed
    }

    /// The Core W name of item `i`, whose body an error lies in.
    pub fn name(&self, i: ItemId) -> &'a str {
        (self.index.program().items())
            .filter(|it| it.span().item == i)
            .find_map(ItemRef::name)
            .expect("a body's item is named")
    }
}

/// The faults of the program `an` loads, whose printed diagnostics `ds` hold an error, with the
/// Core W its tests run from: the program's own when it elaborated, else what of it is still
/// checked (surface.md §1 "Errors of every phase"). Each printed error stands in the items whose
/// bodies it starts in (a row-generic function's copies share the body), else it is the
/// program's; a function left without its body stands at its own; a declaration removed for
/// any reason makes a fault of the program's. `None` when no Core W exists: the program did not
/// parse, or no part of it is left to check.
pub fn around<'a>(an: &'a Analysis, ds: &[Diagnostic]) -> Option<Around<'a>> {
    let sm = an.sources();
    let (prog, report) = match an.program() {
        Ok(prog) => (prog, an.report().expect("parsed")),
        Err(Failure::Parse(_)) => return None,
        Err(Failure::Surface(_)) => {
            let (prog, report, _) = an.rest()?;
            (prog, report)
        }
    };
    let bodies = bodies(sm, prog);
    let mut causes = Vec::new();
    let mut faults = Vec::new();
    for d in ds.iter().filter(|d| d.is_error()) {
        let cause = causes.len();
        if !in_bodies(&bodies, &d.primary, cause, &mut faults) {
            faults.push(Fault {
                site: Site::Program,
                cause,
            });
        }
        let p = &d.primary;
        causes.push(Cause::Error {
            code: d.code,
            at: format!("{}:{}:{}", p.file, p.line, p.col),
        });
    }
    // An absent function no `S-` error lies in was left so by the poison's cascade.
    let left_out = causes.len();
    causes.push(Cause::BodyLeftOut);
    for f in prog
        .fns
        .iter()
        .filter(|f| prog.absent.fns.contains(&f.name))
    {
        let site = Site::Item(f.span.item);
        if !faults.iter().any(|x| x.site == site) {
            faults.push(Fault {
                site,
                cause: left_out,
            });
        }
    }
    let removed_cause = causes.len();
    causes.push(Cause::Removed);
    if !an.removed().is_empty() {
        faults.push(Fault {
            site: Site::Program,
            cause: removed_cause,
        });
    }
    // A removed test is blocked by the first printed error in it, else by the removal.
    let removed = (an.removed().iter())
        .filter_map(|r| match r {
            Removed::Test { path, at } => Some((path, *at)),
            Removed::Declaration { .. } => None,
        })
        .map(|(path, at)| {
            let (file, lo, hi) = sm.range(at);
            let cause = (ds.iter().filter(|d| d.is_error()))
                .position(|d| within(&d.primary, (file, lo, hi)))
                .unwrap_or(removed_cause);
            RemovedTest {
                path: path.clone(),
                at,
                blocked: Blocked {
                    cause,
                    through: Through::Itself,
                },
            }
        })
        .collect();
    let graph = ConstGraph::new(prog);
    let index = Index::new(prog).with_literals(Cow::Borrowed(&report.literals));
    Some(Around {
        index,
        graph,
        faults,
        causes,
        removed,
    })
}

/// A body or item's extent: its file, where it starts, and where it ends (exclusive).
type Extent = (FileId, Loc, Loc);

/// Whether a diagnostic at `at` starts within `e`.
fn within(at: &Location, (file, lo, hi): Extent) -> bool {
    let start = Loc {
        line: at.line,
        col: at.col,
    };
    at.file_id == file && lo <= start && start < hi
}

/// Every body of `prog`'s items with its item: a function's, an extern's model, a handler's
/// clauses and `finally`, a struct's drop, a `const`'s initialiser.
fn bodies(sm: &SourceMap, prog: &Program) -> Vec<(Extent, ItemId)> {
    let mut out = Vec::new();
    for item in prog.items() {
        let mut add = |b: &crate::syntax::Block| out.push((sm.range(b.span), item.span().item));
        match item {
            ItemRef::Fn(f) => add(&f.body),
            ItemRef::Extern(x) => x.body.iter().for_each(add),
            ItemRef::Handler(h) => {
                h.clauses.iter().for_each(|c| add(&c.body));
                h.finally.iter().for_each(add);
            }
            ItemRef::Struct(s) => s.drop.iter().for_each(|d| add(&d.body)),
            ItemRef::Const(c) => add(&c.body),
            ItemRef::Effect(_) | ItemRef::Limit(_) | ItemRef::Enum(_) | ItemRef::Canon(_) => {}
        }
    }
    out
}

/// Adds a fault of `cause` at each item whose body (`bodies`) the error at `at` starts in;
/// whether one does.
fn in_bodies(
    bodies: &[(Extent, ItemId)],
    at: &Location,
    cause: usize,
    faults: &mut Vec<Fault>,
) -> bool {
    let before = faults.len();
    faults.extend(
        (bodies.iter())
            .filter(|(b, _)| within(at, *b))
            .map(|&(_, i)| Fault {
                site: Site::Item(i),
                cause,
            }),
    );
    faults.len() > before
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A reach over items numbered 1 to 6: each item reaches itself and the items `edges` lists
    /// from it, transitively.
    fn reach_of(edges: &'static [(u32, u32)]) -> impl Fn(ItemId) -> ItemSet {
        move |from| {
            let mut seen = ItemSet::default();
            let mut work = vec![from];
            seen.insert(from);
            while let Some(i) = work.pop() {
                for &(a, b) in edges {
                    if ItemId(a) == i && seen.insert(ItemId(b)) {
                        work.push(ItemId(b));
                    }
                }
            }
            seen
        }
    }

    fn item(i: u32, cause: usize) -> Fault {
        Fault {
            site: Site::Item(ItemId(i)),
            cause,
        }
    }

    fn not_run(cause: usize, through: Through) -> Verdict {
        Verdict::NotRun(Blocked { cause, through })
    }

    /// Tests 1 and 2: 1 calls 3, which calls 4; 2 calls 5. An error in 4 blocks 1 through 4,
    /// one in 2 blocks 2 itself, one in 6, which nothing reaches, blocks neither; the first fault
    /// in order names the block, whatever later faults the reach meets too.
    #[test]
    fn a_test_runs_iff_no_fault_lies_in_its_reach() {
        let reach = reach_of(&[(1, 3), (3, 4), (2, 5)]);
        let tests = [ItemId(1), ItemId(2)];
        assert_eq!(
            partition(&tests, &[item(6, 0)], &reach),
            [Verdict::Runs, Verdict::Runs]
        );
        assert_eq!(
            partition(&tests, &[item(6, 0), item(4, 1)], &reach),
            [not_run(1, Through::Item(ItemId(4))), Verdict::Runs]
        );
        assert_eq!(
            partition(&tests, &[item(2, 0), item(5, 1), item(1, 2)], &reach),
            [not_run(2, Through::Itself), not_run(0, Through::Itself)]
        );
        assert_eq!(
            partition(&tests, &[item(5, 0), item(2, 1)], &reach),
            [Verdict::Runs, not_run(0, Through::Item(ItemId(5)))]
        );
    }

    /// A program fault blocks every test, before any item fault after it, without a reach.
    #[test]
    fn a_program_fault_blocks_every_test() {
        let program = Fault {
            site: Site::Program,
            cause: 1,
        };
        let tests = [ItemId(1), ItemId(2)];
        let unasked = |_| panic!("a program fault first needs no reach");
        assert_eq!(
            partition(&tests, &[program, item(1, 0)], unasked),
            [not_run(1, Through::Program); 2]
        );
        assert_eq!(
            partition(&tests, &[item(1, 0), program], reach_of(&[])),
            [not_run(0, Through::Itself), not_run(1, Through::Program)]
        );
        assert_eq!(partition(&tests, &[], unasked), [Verdict::Runs; 2]);
    }
}
