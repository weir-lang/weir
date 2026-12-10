//! What a finished check publishes: each item's interface text (`iface`), what the checker believed at
//! a line (`explain`), and the run-order graph a check visits (`graph`). Reads a finished check.

use super::*;

pub(super) mod explain;
pub(super) mod graph;
pub(super) mod iface;
