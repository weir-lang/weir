//! Written bounds: a capability parameter's `BoundDecl` with its row, `inside`, attributes and
//! opt-ins, and the bound expressions of `bound` items, envelopes and `within` (`BoundExpr`) with
//! their ground atoms (`Ground`, `GroundAtom`, `GroundSpec`).

use std::fmt;

use super::*;

/// A declared capability bound: `E { op: kind, … } any shared local quiet movable forget
/// migrates cross row { a, … } inside(x, …)`. Each attribute narrows the default, which admits
/// every handler of `E`; an opt-in keeps a `pub` function's default from narrowing that
/// component.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundDecl {
    /// Per op, the most permissive clause kind a supplied handler may have.
    pub kinds: Vec<(String, Kind)>,
    pub attrs: Vec<BoundAttr>,
    pub opt_in: Vec<BoundOptIn>,
    /// The clause row a supplied handler may have; `None` is any row.
    pub row: Option<Vec<BoundRowAtom>>,
    /// `inside(x, …)`: what the supplied capability's `with` is installed inside the lifetime
    /// of (R-Bound, R-Held clause 5); empty when unwritten.
    pub inside: Vec<Inside>,
    /// Where the bound is written; `None` when nothing is.
    pub span: Option<Span>,
}

impl BoundDecl {
    /// Whether nothing is written.
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
            && self.attrs.is_empty()
            && self.opt_in.is_empty()
            && self.row.is_none()
            && self.inside.is_empty()
    }
}

/// ` {op: k} attrs row {…}`, a declared bound with its leading space; empty when nothing is.
impl fmt::Display for BoundDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return Ok(());
        }
        f.write_str(" ")?;
        let mut sep = "";
        if !self.kinds.is_empty() {
            f.write_str("{")?;
            for (i, (op, k)) in self.kinds.iter().enumerate() {
                let comma = if i > 0 { ", " } else { "" };
                emit!(f; comma, Name::plain(op), ": ", k)?;
            }
            f.write_str("}")?;
            sep = " ";
        }
        let words =
            (self.attrs.iter().map(|a| a.keyword())).chain(self.opt_in.iter().map(|o| o.keyword()));
        for w in words {
            write!(f, "{sep}{w}")?;
            sep = " ";
        }
        if let Some(row) = &self.row {
            emit!(f; sep, "row {", Commas(row), "}")?;
            sep = " ";
        }
        if !self.inside.is_empty() {
            emit!(f; sep, "inside(", Commas(&self.inside), ")")?;
        }
        Ok(())
    }
}

/// One atom of a capability bound's `row { … }`: an effect or a ground atom by its name, or a
/// wildcard in bound notation, `names any|except {E, …} [ground [except] {g, …}]`: every effect
/// atom but those of the effects `except` names, and the ground atoms its `ground` admits (all
/// seven when omitted). The checker prints a clause row's atoms in this spelling (`eff::Atom`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundRowAtom {
    Name(String),
    Rest {
        /// `None` for `names any`.
        except: Option<Vec<String>>,
        ground: Option<GroundSpec>,
    },
}

impl fmt::Display for BoundRowAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BoundRowAtom::Name(n) => Name::bound(n).fmt(f),
            BoundRowAtom::Rest { except, ground } => {
                match except {
                    None => f.write_str("names any")?,
                    Some(es) => emit!(f; "names except {", Names(es), "}")?,
                }
                if let Some(g) = ground {
                    let except = if g.except { "except " } else { "" };
                    write!(f, " ground {except}{}", g.atoms)?;
                }
                Ok(())
            }
        }
    }
}

/// What an `inside(…)` bound component names: another capability parameter or a borrow
/// parameter of the same signature (its referent), or, in a callback type, `captures`, what
/// the literal handed for it captures (R-Bound).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Inside {
    Name(String),
    Captures,
}

impl Inside {
    /// The word `captures` spells in an `inside(…)` list.
    pub const CAPTURES: &'static str = "captures";

    /// The component a written name stands for.
    pub fn of(name: &str) -> Inside {
        match name {
            Inside::CAPTURES => Inside::Captures,
            n => Inside::Name(n.to_string()),
        }
    }
}

impl fmt::Display for Inside {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Inside::Name(n) => Name::beside(n, &[Inside::CAPTURES]).fmt(f),
            Inside::Captures => f.write_str(Inside::CAPTURES),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundAttr {
    /// Never migrates the task (policy `any`). Implies `Unpinned`.
    Any,
    /// No clause holds what may not move to another thread while it runs a callback argument
    /// (R-Migrate clause 7), or moves the task on the path of that argument's abort (clause
    /// 10); the task may still migrate.
    Unpinned,
    /// A `shared` receiver (its uses borrow the state shared; R-Loan).
    Shared,
    /// A portable token: a `shared` receiver whose state is portable and written only through
    /// synchronised cells (R-ShareCap, R-SharedState).
    Portable,
    /// Starts spawned children on the same thread.
    Local,
    /// No clause reaches a scheduling point.
    Quiet,
    /// No clause may diverge (the clause row holds no `diverge`).
    Terminates,
    /// The instance is not `fix`.
    Movable,
    /// The instance is `forget`.
    Forget,
}

impl BoundAttr {
    /// Every attribute, in the order the printer and diagnostics list them.
    pub const ALL: [BoundAttr; 9] = [
        BoundAttr::Any,
        BoundAttr::Unpinned,
        BoundAttr::Quiet,
        BoundAttr::Local,
        BoundAttr::Terminates,
        BoundAttr::Movable,
        BoundAttr::Forget,
        BoundAttr::Shared,
        BoundAttr::Portable,
    ];

    pub fn keyword(self) -> &'static str {
        match self {
            BoundAttr::Any => "any",
            BoundAttr::Unpinned => "unpinned",
            BoundAttr::Shared => "shared",
            BoundAttr::Portable => "portable",
            BoundAttr::Local => "local",
            BoundAttr::Quiet => "quiet",
            BoundAttr::Terminates => "terminates",
            BoundAttr::Movable => "movable",
            BoundAttr::Forget => "forget",
        }
    }
}

/// A component a `pub` function's bound admits only when declared (R-Bound): undeclared, it
/// takes the narrow value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundOptIn {
    /// May migrate the task (else `any`).
    Migrates,
    /// May start spawned children on another thread (else `local`).
    Cross,
}

impl BoundOptIn {
    pub const ALL: [BoundOptIn; 2] = [BoundOptIn::Migrates, BoundOptIn::Cross];

    pub fn keyword(self) -> &'static str {
        match self {
            BoundOptIn::Migrates => "migrates",
            BoundOptIn::Cross => "cross",
        }
    }

    /// The attribute it keeps a `pub` default from adding, and bound inference from narrowing.
    pub fn instead_of(self) -> BoundAttr {
        match self {
            BoundOptIn::Migrates => BoundAttr::Any,
            BoundOptIn::Cross => BoundAttr::Local,
        }
    }
}

/// A bound expression as written (`limit N = B;`, `fn … within B`, `fn(…) -> T within B`,
/// `within B { … }`): terms joined by `+`, which meets them. `bound::Bound` is what it resolves
/// to (`Index`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundExpr {
    pub terms: Vec<BoundTerm>,
}

/// One term of a bound expression.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundTerm {
    /// A `bound` item's name.
    Named(String),
    /// Written components, at least one; an omitted one is unconstrained.
    Parts {
        names: Option<BoundNames>,
        ground: Option<GroundSpec>,
        edges: Option<Edges>,
    },
}

/// `names any`, `names only {E, …}` or `names except {E, …}`: effect names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundNames {
    Any,
    Only(Vec<String>),
    Except(Vec<String>),
}

/// A ground atom: a fact about the running thread no program declares an effect for, versioned
/// with the language (effect-bounds.md §4.1). Spelled lowercase inside `ground {…}`; W-Name
/// rejects a program effect spelled like the old capitalised atoms (decision 5423).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GroundAtom {
    /// The process heap is taken or given back.
    Heap,
    /// The thread may wait on another thread or the OS.
    Block,
    /// The process does OS-level I/O.
    Io,
    /// The process may end.
    Halt,
    /// An OS thread is started.
    Thread,
    /// The call may not return (R-Residual's divergence graph).
    Diverge,
    /// Unverified foreign code runs with no declared row (R-NoAmbient).
    Foreign,
}

impl GroundAtom {
    pub const ALL: [GroundAtom; 7] = [
        GroundAtom::Heap,
        GroundAtom::Block,
        GroundAtom::Io,
        GroundAtom::Halt,
        GroundAtom::Thread,
        GroundAtom::Diverge,
        GroundAtom::Foreign,
    ];

    /// Its spelling wherever it is written: `ground {…}`, a row, an interface line, a diagnostic.
    pub const fn name(self) -> &'static str {
        match self {
            GroundAtom::Heap => "heap",
            GroundAtom::Block => "block",
            GroundAtom::Io => "io",
            GroundAtom::Halt => "halt",
            GroundAtom::Thread => "thread",
            GroundAtom::Diverge => "diverge",
            GroundAtom::Foreign => "foreign",
        }
    }

    pub fn from_name(s: &str) -> Option<GroundAtom> {
        GroundAtom::ALL.into_iter().find(|a| a.name() == s)
    }

    const fn bit(self) -> u8 {
        1 << self as u8
    }
}

impl fmt::Display for GroundAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A set of ground atoms.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ground(u8);

impl Ground {
    pub const NONE: Ground = Ground(0);
    pub const ALL: Ground = Ground((1 << GroundAtom::ALL.len()) - 1);

    pub const fn of(atoms: &[GroundAtom]) -> Ground {
        let mut g = 0;
        let mut i = 0;
        while i < atoms.len() {
            g |= atoms[i].bit();
            i += 1;
        }
        Ground(g)
    }

    pub const fn contains(self, a: GroundAtom) -> bool {
        self.0 & a.bit() != 0
    }

    pub const fn with(self, a: GroundAtom) -> Ground {
        Ground(self.0 | a.bit())
    }

    pub const fn union(self, o: Ground) -> Ground {
        Ground(self.0 | o.0)
    }

    pub const fn intersect(self, o: Ground) -> Ground {
        Ground(self.0 & o.0)
    }

    /// The atoms not in `self` (`ground except {…}`).
    pub const fn complement(self) -> Ground {
        Ground(Ground::ALL.0 & !self.0)
    }

    pub const fn subset(self, o: Ground) -> bool {
        self.0 & !o.0 == 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Its atoms, in `GroundAtom::ALL` order.
    pub fn iter(self) -> impl Iterator<Item = GroundAtom> + Clone {
        GroundAtom::ALL
            .into_iter()
            .filter(move |&a| self.contains(a))
    }
}

impl fmt::Display for Ground {
    /// `{heap, block}`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (i, a) in self.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            f.write_str(a.name())?;
        }
        f.write_str("}")
    }
}

/// `ground {a, …}`, or `ground except {a, …}` (the complement over the seven atoms).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GroundSpec {
    pub except: bool,
    pub atoms: Ground,
}

impl GroundSpec {
    /// The atoms it admits.
    pub fn admitted(self) -> Ground {
        match self.except {
            true => self.atoms.complement(),
            false => self.atoms,
        }
    }
}

impl BoundExpr {
    /// `edges {…}` alone: an envelope bounding only edges.
    pub fn edges(e: Edges) -> BoundExpr {
        BoundExpr {
            terms: vec![BoundTerm::Parts {
                names: None,
                ground: None,
                edges: Some(e),
            }],
        }
    }

    /// An upper bound on the edges it admits: its written `edges` components met, a named
    /// term read as admitting both (resolving it needs the program's bounds).
    pub fn edges_upper(&self) -> Edges {
        (self.terms.iter()).fold(Edges::ALL, |acc, t| match t {
            BoundTerm::Parts { edges: Some(e), .. } => acc.intersect(*e),
            _ => acc,
        })
    }

    /// The bound items it names.
    pub fn bound_names(&self) -> impl Iterator<Item = &str> {
        self.terms.iter().filter_map(|t| match t {
            BoundTerm::Named(n) => Some(n.as_str()),
            BoundTerm::Parts { .. } => None,
        })
    }

    /// The effects its `names` components name.
    pub fn effect_names(&self) -> impl Iterator<Item = &str> {
        self.terms
            .iter()
            .flat_map(|t| match t {
                BoundTerm::Parts {
                    names: Some(BoundNames::Only(es) | BoundNames::Except(es)),
                    ..
                } => es.as_slice(),
                _ => &[],
            })
            .map(String::as_str)
    }
}

impl fmt::Display for BoundExpr {
    /// `realtime + names except {Log} edges {A}`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, t) in self.terms.iter().enumerate() {
            if i > 0 {
                f.write_str(" + ")?;
            }
            t.fmt(f)?;
        }
        Ok(())
    }
}

impl fmt::Display for BoundTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (names, ground, edges) = match self {
            BoundTerm::Named(n) => return Name::bound(n).fmt(f),
            BoundTerm::Parts {
                names,
                ground,
                edges,
            } => (names, ground, edges),
        };
        let mut sep = "";
        match names {
            None => {}
            Some(BoundNames::Any) => {
                f.write_str("names any")?;
                sep = " ";
            }
            Some(BoundNames::Only(es)) => {
                emit!(f; "names only {", Names(es), "}")?;
                sep = " ";
            }
            Some(BoundNames::Except(es)) => {
                emit!(f; "names except {", Names(es), "}")?;
                sep = " ";
            }
        }
        if let Some(g) = ground {
            let except = if g.except { "except " } else { "" };
            write!(f, "{sep}ground {except}{}", g.atoms)?;
            sep = " ";
        }
        if let Some(e) = edges {
            write!(f, "{sep}edges {e}")?;
        }
        Ok(())
    }
}
