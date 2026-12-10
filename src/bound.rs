//! Effect bounds (docs/research/effect-bounds.md §4, core.md R-Residual, R-BoundSupply,
//! R-Envelope, R-GroundCharge): a `Bound` of effect names, ground atoms and edges, and the one
//! admission predicate, `Bound::admits`. The checker's sites (R-Residual, R-BoundSupply,
//! R-Envelope, R-Dyn clause 2, the surface S-Cap hint) and the `effect-row` monitor all decide
//! "within the bound" here.

use std::collections::BTreeSet;
use std::fmt;

use crate::syntax::{
    BoundExpr, BoundNames, BoundTerm, Edges, EffectDecl, Ground, GroundAtom, effect_reaches,
};

/// An edge an extent may take: abort/unwind (`A`) or suspend (`S`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeKind {
    A,
    S,
}

impl EdgeKind {
    /// Whether `edges` holds this edge.
    pub fn within(self, edges: Edges) -> bool {
        match self {
            EdgeKind::A => edges.a,
            EdgeKind::S => edges.s,
        }
    }
}

impl fmt::Display for EdgeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            EdgeKind::A => "A",
            EdgeKind::S => "S",
        })
    }
}

/// What the predicate reads of the program: its effect declarations.
pub trait Effects {
    /// The declaration of effect `name`, if one is declared.
    fn effect(&self, name: &str) -> Option<&EffectDecl>;
    /// How many effects are declared: inclusion walks go no deeper.
    fn effect_count(&self) -> usize;

    /// Whether a capability of `sub` is one of `sup`: the same effect, or one including it
    /// through its parents, transitively (W-Cap clause 7).
    fn includes(&self, sub: &str, sup: &str) -> bool {
        effect_reaches(&|n| self.effect(n), self.effect_count(), sub, &mut |e| {
            e == sup
        })
    }

    /// Whether `e` declares op `op` itself, not through a parent.
    fn declares_own(&self, e: &EffectDecl, op: &str) -> bool {
        e.own_ops().iter().any(|o| o.name == op)
    }

    /// The effect declaring op `op` among those `effect` includes (W-Cap clause 9): what
    /// performing `op` on a capability of `effect` is charged as.
    fn declaring<'s>(&'s self, effect: &'s str, op: &str) -> Option<&'s str> {
        let get = |n: &str| self.effect(n);
        let declares = |e: &EffectDecl| self.declares_own(e, op);
        let d = get(effect)?;
        if declares(d) {
            return Some(effect);
        }
        (d.lineage(&get).into_iter())
            .find(|e| declares(e))
            .map(|e| e.name.as_str())
    }

    /// The effects declaring the ops a capability of `effect` has (its lineage's that declare
    /// one), or `effect` itself when the program does not declare it: the ops a name set of
    /// `{effect}` holds, each keyed by its declaring effect. An effect of the lineage that
    /// declares no op and includes none (`Sys`, `Reactor`, `Loopback`, a program's
    /// `effect E {}`) is one op of its own, the capability itself: what the built-ins taking it
    /// do with it (`sys_run`, the device built-ins), so a name set holds it only by naming it
    /// (decision 5760).
    fn op_owners(&self, effect: &str) -> Vec<String> {
        let get = |n: &str| self.effect(n);
        match get(effect) {
            Some(d) => (d.lineage(&get).into_iter())
                .filter(|e| !e.own_ops().is_empty() || e.parents.is_empty())
                .map(|e| e.name.clone())
                .collect(),
            None => vec![effect.to_string()],
        }
    }
}

/// One thing code is charged with inside a bounded extent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Charge<'a> {
    /// Op `op` performed, charged as `effect`, the effect declaring it (W-Cap clause 9).
    Op { effect: &'a str, op: &'a str },
    /// A capability of `effect` named or handed (a declared parameter, a callee's row atom, a
    /// clause row's atom): every op of it.
    Effect(&'a str),
    /// A ground atom.
    Ground(GroundAtom),
    /// An edge the extent takes.
    Edge(EdgeKind),
}

impl fmt::Display for Charge<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Charge::Op { effect, op } => write!(f, "{effect}.{op}"),
            Charge::Effect(effect) => f.write_str(effect),
            Charge::Ground(g) => g.fmt(f),
            Charge::Edge(e) => write!(f, "edge {e}"),
        }
    }
}

/// The protocol component of a bound: which ops of instances supplied from outside the extent
/// may run in it. A set holds the ops its effects declare, closed over inclusion (`{Alloc}`
/// holds `alloc`, `resize` and `free`, `{Free}` only `free`); it is kept as the effects declaring
/// those ops (`Effects::op_owners`), so the lattice operations are set operations and need no
/// program. `Only` is closed; `Except` admits an effect declared later.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Names {
    Any,
    Only(BTreeSet<String>),
    Except(BTreeSet<String>),
}

impl Names {
    /// The ops `effects` declare, keyed by declaring effect.
    pub fn ops_of<'e>(
        effects: impl IntoIterator<Item = &'e str>,
        env: &(impl Effects + ?Sized),
    ) -> BTreeSet<String> {
        effects.into_iter().flat_map(|e| env.op_owners(e)).collect()
    }

    /// `names only {effects}`.
    pub fn only<'e>(
        effects: impl IntoIterator<Item = &'e str>,
        env: &(impl Effects + ?Sized),
    ) -> Names {
        Names::Only(Names::ops_of(effects, env))
    }

    /// `names except {effects}`.
    pub fn except<'e>(
        effects: impl IntoIterator<Item = &'e str>,
        env: &(impl Effects + ?Sized),
    ) -> Names {
        Names::Except(Names::ops_of(effects, env))
    }

    /// Whether the set holds the ops `owner` declares.
    fn holds(&self, owner: &str) -> bool {
        match self {
            Names::Any => true,
            Names::Only(s) => s.contains(owner),
            Names::Except(s) => !s.contains(owner),
        }
    }

    /// Whether every op of `self` is one of `o`'s.
    pub fn within(&self, o: &Names) -> bool {
        match (self, o) {
            (_, Names::Any) => true,
            (Names::Any, _) => false,
            (Names::Only(a), Names::Only(b)) => a.is_subset(b),
            (Names::Only(a), Names::Except(b)) => a.is_disjoint(b),
            (Names::Except(_), Names::Only(_)) => false,
            (Names::Except(a), Names::Except(b)) => b.is_subset(a),
        }
    }

    /// The ops both hold.
    pub fn meet(&self, o: &Names) -> Names {
        match (self, o) {
            (Names::Any, x) | (x, Names::Any) => x.clone(),
            (Names::Only(a), Names::Only(b)) => Names::Only(a.intersection(b).cloned().collect()),
            (Names::Only(a), Names::Except(b)) | (Names::Except(b), Names::Only(a)) => {
                Names::Only(a.difference(b).cloned().collect())
            }
            (Names::Except(a), Names::Except(b)) => Names::Except(a.union(b).cloned().collect()),
        }
    }
}

/// What may happen while code bounded by it runs (its extent, effect-bounds.md §4.3): the ops
/// it may perform on instances supplied from outside, the ground atoms it may charge, and the
/// edges it may take. An omitted component is unconstrained.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bound {
    pub names: Names,
    pub ground: Ground,
    pub edges: Edges,
}

impl Bound {
    /// Names any, every ground atom, edges `{A, S}`.
    pub const UNBOUNDED: Bound = Bound {
        names: Names::Any,
        ground: Ground::ALL,
        edges: Edges::ALL,
    };

    /// Whether the bound admits `charge`: an op whose declaring effect `names` holds, a
    /// capability all of whose ops it holds, a ground atom `ground` holds, an edge `edges` holds.
    pub fn admits(&self, c: Charge<'_>, env: &(impl Effects + ?Sized)) -> bool {
        match c {
            Charge::Op { effect, .. } => self.names.holds(effect),
            Charge::Effect(e) => match &self.names {
                Names::Any => true,
                n => env.op_owners(e).iter().all(|d| n.holds(d)),
            },
            Charge::Ground(g) => self.ground.contains(g),
            Charge::Edge(e) => e.within(self.edges),
        }
    }

    /// Whether everything this bound admits, `o` admits (`fn() env B <: fn() env B'` iff
    /// `B within B'`): names by their ops, ground and edges by subset.
    pub fn within(&self, o: &Bound) -> bool {
        self.names.within(&o.names) && self.ground.subset(o.ground) && self.edges.subset(o.edges)
    }

    /// Bound expression `e` resolved: its terms met, a `bound` name by `named`, each `names`
    /// list as the ops its effects declare, an omitted component unconstrained. A name `named`
    /// does not know stands for the unbounded bound (W-Name reports it).
    pub fn resolve(
        e: &BoundExpr,
        named: impl Fn(&str) -> Option<Bound>,
        env: &(impl Effects + ?Sized),
    ) -> Bound {
        (e.terms.iter()).fold(Bound::UNBOUNDED, |acc, t| {
            let b = match t {
                BoundTerm::Named(n) => named(n),
                BoundTerm::Parts {
                    names,
                    ground,
                    edges,
                } => Some(Bound {
                    names: match names {
                        None | Some(BoundNames::Any) => Names::Any,
                        Some(BoundNames::Only(es)) => {
                            Names::only(es.iter().map(String::as_str), env)
                        }
                        Some(BoundNames::Except(es)) => {
                            Names::except(es.iter().map(String::as_str), env)
                        }
                    },
                    ground: ground.map_or(Ground::ALL, |g| g.admitted()),
                    edges: edges.unwrap_or(Edges::ALL),
                }),
            };
            b.map_or(acc.clone(), |b| acc.meet(&b))
        })
    }

    /// `self + o`: what both admit.
    pub fn meet(&self, o: &Bound) -> Bound {
        Bound {
            names: self.names.meet(&o.names),
            ground: self.ground.intersect(o.ground),
            edges: self.edges.intersect(o.edges),
        }
    }
}

impl fmt::Display for Bound {
    /// The bound expanded, as a bound expression: each constrained component, `names any` when
    /// none is.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let set = |s: &BTreeSet<String>| s.iter().cloned().collect::<Vec<_>>().join(", ");
        let mut parts = Vec::new();
        match &self.names {
            Names::Any => {}
            Names::Only(s) => parts.push(format!("names only {{{}}}", set(s))),
            Names::Except(s) => parts.push(format!("names except {{{}}}", set(s))),
        }
        if self.ground != Ground::ALL {
            parts.push(format!("ground {}", self.ground));
        }
        if self.edges != Edges::ALL {
            parts.push(format!("edges {}", self.edges));
        }
        if parts.is_empty() {
            return f.write_str("names any");
        }
        f.write_str(&parts.join(" "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{FileId, Program};

    struct Prog<'p>(&'p Program);

    impl Effects for Prog<'_> {
        fn effect(&self, name: &str) -> Option<&EffectDecl> {
            self.0.effects.iter().find(|e| e.name == name)
        }
        fn effect_count(&self) -> usize {
            self.0.effects.len()
        }
    }

    fn program(src: &str) -> Program {
        let mut sm = crate::syntax::SourceMap::default();
        let mut p = crate::surface::parse_prelude(&mut sm);
        crate::syntax::parse_into(&mut p, &mut sm, FileId::USER, "t.w", src).expect("parses");
        p
    }

    fn names(n: Names) -> Bound {
        Bound {
            names: n,
            ..Bound::UNBOUNDED
        }
    }

    const PROG: &str = "effect Log { tail op log(x: Int) -> Unit; }\n\
                        effect Out : Stdout { }\n\
                        fn main() -> Int { 1 }\n";

    #[test]
    fn admits_over_inclusion() {
        let p = program(PROG);
        let env = Prog(&p);
        let alloc = names(Names::only(["Alloc"], &env));
        let free = names(Names::only(["Free"], &env));
        assert!(alloc.admits(Charge::Effect("Alloc"), &env));
        assert!(
            alloc.admits(Charge::Effect("Free"), &env),
            "Alloc includes Free"
        );
        let op = |effect, op| Charge::Op { effect, op };
        assert!(alloc.admits(op("Alloc", "alloc"), &env));
        assert!(alloc.admits(op("Free", "free"), &env));
        assert!(free.admits(op("Free", "free"), &env));
        assert!(!free.admits(op("Alloc", "alloc"), &env));
        assert!(!free.admits(Charge::Effect("Alloc"), &env));
        assert!(free.admits(Charge::Effect("Free"), &env));
        assert!(!alloc.admits(Charge::Effect("Log"), &env), "no clause 5");
        let stdout = names(Names::only(["Stdout"], &env));
        assert!(
            stdout.admits(Charge::Effect("Out"), &env),
            "Out's ops are Stdout's"
        );
        let none = names(Names::only([], &env));
        assert!(!none.admits(Charge::Effect("Log"), &env));
        let not_log = names(Names::except(["Log"], &env));
        assert!(!not_log.admits(op("Log", "log"), &env));
        assert!(
            not_log.admits(op("Later", "go"), &env),
            "except admits a later effect"
        );
        assert!(not_log.admits(Charge::Effect("Alloc"), &env));
        let not_free = names(Names::except(["Free"], &env));
        assert!(not_free.admits(op("Alloc", "alloc"), &env));
        assert!(
            !not_free.admits(Charge::Effect("Alloc"), &env),
            "Alloc does free"
        );
    }

    /// An op-less effect that includes none is one op of its own: a name set holds a
    /// capability of it, and of an effect including it, only by naming it (decision 5760).
    #[test]
    fn opless_effect_is_its_own_op() {
        let p = program(
            "effect Marker { }\n\
             effect MyMarker : Marker { }\n\
             effect Log2 : Marker { tail op log(x: Int) -> Unit; }\n\
             fn main() -> Int { 1 }\n",
        );
        let env = Prog(&p);
        let signal = names(Names::only(["Signal"], &env));
        for e in ["Sys", "Reactor", "Loopback", "Marker", "MyMarker"] {
            assert!(!signal.admits(Charge::Effect(e), &env), "{e} is not Signal");
        }
        let sys = names(Names::only(["Sys"], &env));
        assert!(sys.admits(Charge::Effect("Sys"), &env));
        assert!(!sys.admits(Charge::Effect("Loopback"), &env));
        let not_sys = names(Names::except(["Sys"], &env));
        assert!(!not_sys.admits(Charge::Effect("Sys"), &env));
        assert!(not_sys.admits(Charge::Effect("Reactor"), &env));
        let marker = names(Names::only(["Marker"], &env));
        assert!(
            marker.admits(Charge::Effect("MyMarker"), &env),
            "by inclusion"
        );
        assert!(!marker.admits(Charge::Effect("Log2"), &env), "Log2 logs");
        let log2 = names(Names::only(["Log2"], &env));
        assert!(log2.admits(Charge::Effect("Marker"), &env));
        let marker_op = Charge::Op {
            effect: "Marker",
            op: "mark",
        };
        assert!(names(Names::only(["Marker"], &env)).admits(marker_op, &env));
        assert!(!names(Names::except(["Marker"], &env)).admits(marker_op, &env));
        assert_eq!(sys.to_string(), "names only {Sys}");
    }

    #[test]
    fn ground_and_edges() {
        let rt = Bound {
            names: Names::Any,
            ground: Ground::of(&[GroundAtom::Halt]),
            edges: Edges { a: true, s: false },
        };
        let env = program(PROG);
        let env = Prog(&env);
        assert!(rt.admits(Charge::Ground(GroundAtom::Halt), &env));
        assert!(!rt.admits(Charge::Ground(GroundAtom::Heap), &env));
        assert!(rt.admits(Charge::Edge(EdgeKind::A), &env));
        assert!(!rt.admits(Charge::Edge(EdgeKind::S), &env));
        let not_io = Ground::of(&[GroundAtom::Io]).complement();
        assert!(!not_io.contains(GroundAtom::Io));
        assert!(not_io.contains(GroundAtom::Foreign));
        assert_eq!(not_io.complement(), Ground::of(&[GroundAtom::Io]));
        assert_eq!(Ground::NONE.complement(), Ground::ALL);
        assert_eq!(rt.to_string(), "ground {halt} edges {A}");
        assert_eq!(Bound::UNBOUNDED.to_string(), "names any");
    }

    #[test]
    fn within_and_meet() {
        let p = program(PROG);
        let env = Prog(&p);
        let only = |e: &[&str]| Names::only(e.iter().copied(), &env);
        let except = |e: &[&str]| Names::except(e.iter().copied(), &env);
        assert!(only(&["Free"]).within(&only(&["Alloc"])));
        assert!(!only(&["Alloc"]).within(&only(&["Free"])));
        assert!(only(&["Log"]).within(&except(&["Alloc"])));
        assert!(!only(&["Alloc"]).within(&except(&["Free"])));
        assert!(
            !except(&["Log"]).within(&only(&["Alloc", "Log"])),
            "open universe"
        );
        assert!(except(&["Alloc"]).within(&except(&["Free"])));
        assert!(!except(&["Free"]).within(&except(&["Alloc"])));
        assert!(only(&["Log"]).within(&Names::Any));
        assert!(!Names::Any.within(&only(&["Log"])));
        assert!(Names::Any.within(&Names::Any));
        assert_eq!(only(&["Alloc"]).meet(&only(&["Free"])), only(&["Free"]));
        assert_eq!(
            only(&["Alloc", "Log"]).meet(&except(&["Log"])),
            only(&["Alloc"])
        );
        let alloc_only = only(&["Alloc"]).meet(&except(&["Free"]));
        let b = names(alloc_only.clone());
        assert!(b.admits(
            Charge::Op {
                effect: "Alloc",
                op: "alloc"
            },
            &env
        ));
        assert!(!b.admits(
            Charge::Op {
                effect: "Free",
                op: "free"
            },
            &env
        ));
        assert_eq!(
            except(&["Log"]).meet(&except(&["Free"])),
            except(&["Log", "Free"])
        );
        assert_eq!(Names::Any.meet(&only(&["Log"])), only(&["Log"]));
        let a = Bound {
            names: only(&["Free"]),
            ground: Ground::of(&[GroundAtom::Halt]),
            edges: Edges::default(),
        };
        let b = Bound {
            names: only(&["Alloc"]),
            ground: Ground::of(&[GroundAtom::Halt, GroundAtom::Heap]),
            edges: Edges { a: true, s: false },
        };
        assert!(a.within(&b));
        assert!(!b.within(&a));
        assert_eq!(a.meet(&b), a);
        assert!(a.within(&Bound::UNBOUNDED));
    }
}
