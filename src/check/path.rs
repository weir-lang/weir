//! Place paths as signatures spell them: what a path is rooted at (`Root`), its steps (`Step`),
//! and a function's footprint (design §5.1, core.md R-Footprint): which fields behind an `&mut`
//! parameter it may write (`Footprint`, `ParamFoot`).

use super::*;

/// What a place path is rooted at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Root {
    /// A local, a temporary, or drop glue's `self`.
    Value,
    /// A clause's or `finally`'s handler state itself (`self`), which has no type of its own:
    /// the interpreter reaches it field by field only.
    State,
    /// Storage reached through handler state (`self.f`, and paths through it).
    InState,
}

/// One step of a place below the storage it lies in, as loans, footprints and field terms
/// spell it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Step {
    Field(std::sync::Arc<str>),
    /// Into a box's contents.
    Deref,
    /// Payload `i` of variant `v` below a matched place.
    Payload(std::sync::Arc<str>, usize),
    /// A slice's, byte view's or `Str`'s length, held by the borrow or value, not in storage.
    Len,
    /// Into the element storage a place holds behind a `Ptr` or `Slice` (R-Footprint clause
    /// 1): only footprints spell it, and it meets every element range of that storage.
    Elems,
    /// The one element of that storage at the index the callee's parameter (its position and
    /// name) holds at entry (R-Footprint clauses 6, 8): only footprints spell it, as the last
    /// step, and at a call it is an element range of one slot.
    Slot(usize, std::sync::Arc<str>),
    /// A step no loan knows: the place lies somewhere below the steps before it.
    Any,
}

impl Step {
    pub(super) fn field(f: impl AsRef<str>) -> Step {
        Step::Field(f.as_ref().into())
    }
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Step::Field(x) => f.write_str(x),
            Step::Deref => f.write_str("*"),
            Step::Payload(v, i) => write!(f, "{v}.{i}"),
            Step::Len => f.write_str("len"),
            Step::Elems => f.write_str("[..]"),
            Step::Slot(_, i) => write!(f, "[{i}]"),
            Step::Any => f.write_str(".."),
        }
    }
}

/// The longest field path a footprint keeps; deeper ones are cut to their covering prefix.
const MAX_PATH: usize = 8;

/// The places of `*p` a function may write through `&mut` parameter `p`: paths, each covering
/// the paths it prefixes, or every one. A path ending in `[..]` (`Step::Elems`) is element
/// storage held below the path before it, behind a `Ptr` or `Slice`, which no field names; one
/// ending in `[i]` (`Step::Slot`) is the element of it at the index parameter `i` holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Footprint {
    All,
    Paths(BTreeSet<Vec<Step>>),
}

/// Whether `s` is a step into element storage: all of it, or one slot.
pub(super) fn is_elements(s: &Step) -> bool {
    matches!(s, Step::Elems | Step::Slot(..))
}

/// Adds `path` to a footprint's paths, a slot covered by the whole element storage there.
fn insert(paths: &mut BTreeSet<Vec<Step>>, path: Vec<Step>) {
    match path.split_last() {
        Some((Step::Slot(..), pre)) => {
            if paths
                .iter()
                .any(|p| p.split_last() == Some((&Step::Elems, pre)))
            {
                return;
            }
        }
        Some((Step::Elems, pre)) => {
            paths.retain(|p| !matches!(p.split_last(), Some((Step::Slot(..), q)) if q == pre));
        }
        _ => {}
    }
    paths.insert(path);
}

static NO_WRITES: Footprint = Footprint::Paths(BTreeSet::new());

impl Footprint {
    /// Writes nothing; a static so a parameter without a footprint can borrow it.
    pub(super) const NONE: &'static Footprint = &NO_WRITES;

    /// Adds the writes of `other`, each under field path `prefix`.
    pub(super) fn add_under(&mut self, prefix: &[Step], other: &Footprint) {
        let Footprint::Paths(mine) = self else {
            return;
        };
        match other {
            Footprint::All if prefix.is_empty() => *self = Footprint::All,
            Footprint::All => {
                mine.insert(prefix.to_vec());
            }
            Footprint::Paths(ps) => {
                for p in ps {
                    if prefix.is_empty() && p.is_empty() {
                        *self = Footprint::All;
                        return;
                    }
                    // A path no type has (a recursive call handing `&mut p.f` to itself over
                    // an unknown type) would grow every round: its prefix covers it, and the
                    // element storage it ends in stays its last step, whole.
                    let mut path: Vec<Step> =
                        prefix.iter().chain(p).take(MAX_PATH).cloned().collect();
                    if p.last().is_some_and(is_elements) && path.last() != p.last() {
                        path.pop();
                        path.push(Step::Elems);
                    }
                    insert(mine, path);
                }
            }
        }
    }

    /// The footprint `self` is at a call: each slot the callee names by its parameter `k` is
    /// `fixed(k)`, the caller's own slot when the argument is one of the caller's parameters
    /// holding its entry value, else the whole element storage.
    pub(super) fn at_call(&self, fixed: impl Fn(usize) -> Option<Step>) -> Footprint {
        let Footprint::Paths(ps) = self else {
            return Footprint::All;
        };
        let mut out = BTreeSet::new();
        for p in ps {
            let mut p = p.clone();
            if let Some(Step::Slot(k, _)) = p.last() {
                let s = fixed(*k).unwrap_or(Step::Elems);
                p.pop();
                p.push(s);
            }
            insert(&mut out, p);
        }
        Footprint::Paths(out)
    }

    /// Whether a write it covers may change the field at `path`: a path of it prefixes `path`
    /// or extends it.
    pub(super) fn touches(&self, path: &[Step]) -> bool {
        match self {
            Footprint::All => true,
            Footprint::Paths(ps) => ps.iter().any(|p| p.iter().zip(path).all(|(a, b)| a == b)),
        }
    }

    pub(super) fn is_all(&self) -> bool {
        matches!(self, Footprint::All)
    }

    /// As `weir interface` prints it: `{len, data}`.
    pub(super) fn show(&self) -> String {
        match self {
            Footprint::All => "everything".into(),
            Footprint::Paths(ps) => {
                let path = |p: &Vec<Step>| p.iter().map(Step::to_string).collect::<Vec<_>>();
                let items: Vec<String> = ps.iter().map(|p| path(p).join(".")).collect();
                format!("{{{}}}", items.join(", "))
            }
        }
    }
}

/// An `&mut` parameter of the code unit being checked, or of the body a lock runs in it, or a
/// parameter borrowing a mutex whose payload holds an `&mut`, and what the body writes through it.
#[derive(Clone, Debug)]
pub(super) struct ParamFoot {
    pub(super) index: usize,
    pub(super) local: usize,
    /// What the argument pointed to at entry, and what the `&mut`s there did, transitively; of
    /// a mutex, what its payload's did.
    pub(super) referents: BTreeSet<usize>,
    /// `referents` and what the `&mut`s there pointed to at entry, transitively: storage a
    /// write through the parameter may land on.
    pub(super) written: BTreeSet<usize>,
    pub(super) foot: Footprint,
    /// The body may change a shape in what the argument pointed to at entry: it retired that
    /// storage's variant node (R-ShapeStable clauses 4 and 5).
    pub(super) moves: bool,
}
