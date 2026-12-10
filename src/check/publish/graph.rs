//! The run-order edges a check visits (`run_graph`), the static half of the control-conformance
//! oracle (`crate::conform`).

use super::*;
use crate::conform::Graph;

/// The run-order graph of `prog`: every edge its check visits, whatever its verdict.
pub fn run_graph(prog: &Program) -> Graph {
    let (d, _) = Driver::check_program(prog, Some(sites()));
    visited(d.probe())
}

/// The cold check of `prog` (`report` with nothing to reuse) and its run-order graph
/// (`run_graph`), from one pass where the two would run the check twice.
pub(crate) fn report_and_graph(prog: &Program) -> (Report, Graph) {
    let (d, diags) = Driver::check_program(prog, Some(sites()));
    let (report, _, probe) = d.report(diags);
    (report, visited(probe))
}

fn sites<'p>() -> Box<Probe<'p>> {
    Box::new(Probe::Sites(SiteProbe::default()))
}

/// The edges a check recorded in its site probe `probe`.
fn visited(probe: Option<Box<Probe<'_>>>) -> Graph {
    let Some(Probe::Sites(mut p)) = probe.map(|p| *p) else {
        unreachable!("installs a site probe")
    };
    p.decls.append(&mut p.edges);
    (p.decls.into_iter())
        .chain(p.passes.into_values().flatten())
        .collect()
}
