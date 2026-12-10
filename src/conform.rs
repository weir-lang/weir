//! The control-conformance oracle (research/run-order.md §4.4): every run of a program is a walk
//! of the run-order graph its check visited. The checker records, as a `Graph`, each place it
//! checks code to run (`check::run_graph`); the interpreter records, as a `Walk`, each place
//! code ran (`interp::explore` given a walk). A run step with no edge in the graph is code the
//! checker never checked where it runs, found whether or not a monitor fires.
//!
//! Sites are `ExprId`s and `BlockId`s, which both sides read off the same AST; spans only
//! render a miss.

use std::collections::{BTreeMap, HashSet};
use std::fmt;

use crate::syntax::{BlockId, ExprId, Render, SourceMap, Span};

/// Where in its code unit code runs: during an expression's transfer of control (a call, a
/// perform, an allocation, a `resume`, an exit), where a block ends, or where a `match` arm's
/// body ends (an arm has no block).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Point {
    At(ExprId),
    End(BlockId),
    ArmEnd(ExprId),
}

/// A run-order node and the point it runs at (research/run-order.md §4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Edge {
    /// The `on_abort` guard of guarded expression `guard` runs for an abort at `at`, the
    /// point of the guard's own unit the abort leaves through.
    Guard { at: ExprId, guard: ExprId },
    /// An owner value is released through its backing at `at`.
    Release { at: Point },
    /// An owner's backing runs a clause (`alloc`, `free`) for the code at `at`: where the owner
    /// is allocated through or released, and where control is in the activation that made it.
    Backing { at: Point },
    /// The exit of `with` expression `with` (its `finally`, the state's drop) runs for an
    /// abort that leaves the `with`'s unit through `at` and crosses it.
    Finally { at: ExprId, with: ExprId },
    /// The exits of the root's installations of `main`'s foreign effects (W-Root clause 6)
    /// run for an abort that leaves `main`: the root's one `with` site, around its one call.
    RootFinally,
}

impl Edge {
    pub fn node(&self) -> Node {
        match self {
            Edge::Guard { .. } => Node::Guard,
            Edge::Release { .. } => Node::Release,
            Edge::Backing { .. } => Node::Backing,
            Edge::Finally { .. } | Edge::RootFinally => Node::Finally,
        }
    }
}

/// The kind of an `Edge`, for a run step whose site the interpreter could not name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Node {
    Guard,
    Start,
    Release,
    Backing,
    Finally,
}

impl Node {
    pub const ALL: [Node; 4] = [Node::Guard, Node::Release, Node::Backing, Node::Finally];

    /// The node's name in a finding kind (`unconformed[guard]`).
    pub fn name(self) -> &'static str {
        match self {
            Node::Guard => "guard",
            Node::Start => "start",
            Node::Release => "release",
            Node::Backing => "backing",
            Node::Finally => "finally",
        }
    }
}

impl fmt::Display for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Node::Guard => "guard run",
            Node::Start => "child start",
            Node::Release => "owner release",
            Node::Backing => "backing entry",
            Node::Finally => "with exit",
        })
    }
}

/// The edges a check visited: each instance's last pass, muted and rolled-back checks excluded.
#[derive(Debug, Default)]
pub struct Graph(HashSet<Edge>);

impl Graph {
    pub fn contains(&self, e: &Edge) -> bool {
        self.0.contains(e)
    }
}

impl FromIterator<Edge> for Graph {
    fn from_iter<I: IntoIterator<Item = Edge>>(it: I) -> Self {
        Graph(it.into_iter().collect())
    }
}

/// Where a walked edge was first seen: the spans of its point and of its node's site, and the
/// choices of the path that took it (`weir run --coins`; a walked run meets no pause point).
#[derive(Clone, Debug)]
pub struct Seen {
    pub at: Span,
    pub node: Span,
    pub coins: Vec<bool>,
}

/// The edges runs took, over every path explored, with where each was first seen, and the
/// steps whose site was not known (`Node`, at the span the run was at).
#[derive(Debug, Default)]
pub struct Walk {
    edges: BTreeMap<Edge, Seen>,
    unsited: BTreeMap<Node, Seen>,
}

impl Walk {
    /// Edge `edge`, its point at `at` and its node's site at `node`, taken on the path whose
    /// choices so far are `coins`.
    pub fn record(&mut self, edge: Edge, at: Span, node: Span, coins: &[bool]) {
        (self.edges.entry(edge)).or_insert_with(|| Seen {
            at,
            node,
            coins: coins.to_vec(),
        });
    }

    /// A `node` step at `at` whose site the run could not name.
    pub fn unsited(&mut self, node: Node, at: Span, coins: &[bool]) {
        (self.unsited.entry(node)).or_insert_with(|| Seen {
            at,
            node: at,
            coins: coins.to_vec(),
        });
    }

    /// The steps of this walk that are no edge of `graph`, edges first, in site order.
    pub fn misses<'w>(&'w self, graph: &Graph) -> Vec<Miss<'w>> {
        let edges = (self.edges.iter())
            .filter(|(e, _)| !graph.contains(e))
            .map(|(&e, seen)| Miss::Edge(e, seen));
        let unsited = (self.unsited.iter()).map(|(&n, seen)| Miss::Unsited(n, seen));
        edges.chain(unsited).collect()
    }
}

/// A run step outside the graph.
#[derive(Clone, Copy, Debug)]
pub enum Miss<'w> {
    Edge(Edge, &'w Seen),
    Unsited(Node, &'w Seen),
}

impl Miss<'_> {
    pub fn node(&self) -> Node {
        match self {
            Miss::Edge(e, _) => e.node(),
            Miss::Unsited(n, _) => *n,
        }
    }
}

impl Render for Miss<'_> {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (Miss::Edge(_, seen) | Miss::Unsited(_, seen)) = *self;
        let (at, node) = (sm.at(seen.at), sm.at(seen.node));
        match *self {
            Miss::Edge(Edge::Guard { .. }, _) => write!(
                f,
                "{at}: the guard of the expression at {node} ran for an abort here, which the check never ran it at"
            )?,
            Miss::Edge(Edge::Release { .. }, _) => write!(
                f,
                "{at}: an owner was released here, which the check never released one at"
            )?,
            Miss::Edge(Edge::Backing { .. }, _) => write!(
                f,
                "{at}: an owner's backing ran a clause for the code here, which the check never entered a backing at"
            )?,
            Miss::Edge(Edge::Finally { .. }, _) => write!(
                f,
                "{at}: the `with` at {node} ran its exit for an abort here, which the check never ran it at"
            )?,
            Miss::Edge(Edge::RootFinally, _) => write!(
                f,
                "{at}: the root's installation of a foreign effect around `main` ran its exit for an abort leaving `main` here, which the check never ran it for"
            )?,
            Miss::Unsited(node, _) => {
                write!(f, "{at}: a step ({node}) with no site the run could name")?
            }
        }
        let coins = crate::coins::CoinPath::of_coins(seen.coins.clone());
        write!(f, " (--coins {coins})")
    }
}
