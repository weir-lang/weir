//! Row atoms (R-Residual, effect-bounds.md §4.1): an effect instance as written, a ground atom,
//! or the wildcard a bound or an extern stands for; rows as bounds admit and print them.

use super::*;

/// An atom of a clause row or a residual row (R-Residual): an effect instance as written, a
/// ground atom, or the wildcard a bound or an extern stands for.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Atom {
    /// Every effect atom but those of the effects `except` (by name), and the ground atoms of
    /// `ground`: the row of a capability a bound with open names bounds (`*` when it admits
    /// everything, the row of a bound that assumes nothing or of an extern with no declared row,
    /// R-NoAmbient; `*\diverge` that of a `terminates` bound).
    Rest {
        except: BTreeSet<String>,
        ground: Ground,
    },
    /// A ground atom (effect-bounds.md §4.1).
    Ground(GroundAtom),
    /// An effect instance (`Cell<Int>`).
    Named(EffAtom),
}

impl Atom {
    /// `*`: every atom.
    pub(super) fn any() -> Atom {
        Atom::Rest {
            except: BTreeSet::new(),
            ground: Ground::ALL,
        }
    }
    /// `*\diverge`: every atom but `diverge`, the row of a `terminates` bound.
    pub(super) fn terminates() -> Atom {
        Atom::Rest {
            except: BTreeSet::new(),
            ground: Ground::of(&[GroundAtom::Diverge]).complement(),
        }
    }
    /// The atom of an effect with no arguments, as rows are written.
    pub(super) fn named(name: impl Into<String>) -> Atom {
        Atom::Named(EffAtom::named(name))
    }
    /// The atom a written row atom (`row {…}`, an extern's `with {…}`, an interface's ambient
    /// line) stands for: a ground atom by its name (`GroundAtom::from_name`), else an effect's.
    pub(super) fn row(name: &str) -> Atom {
        GroundAtom::from_name(name)
            .map_or_else(|| Atom::Named(EffAtom::printed(name)), Atom::Ground)
    }
    /// Whether a row holding this atom holds `a`: the same atom, or one a wildcard admits.
    pub(super) fn admits(&self, a: &Atom) -> bool {
        match (self, a) {
            (Atom::Rest { except, ground }, x) => match x {
                Atom::Rest {
                    except: e,
                    ground: g,
                } => except.is_subset(e) && g.subset(*ground),
                Atom::Ground(g) => ground.contains(*g),
                Atom::Named(n) => !except.contains(n.effect()),
            },
            (x, y) => x == y,
        }
    }
}

/// An effect instance as written (`Cell<Int>`), which orders as its text, keeping where the
/// effect's name ends.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EffAtom {
    key: String,
    effect_len: usize,
}

impl EffAtom {
    /// An effect with no arguments, as rows and `drops` bounds name it.
    pub(super) fn named(name: impl Into<String>) -> EffAtom {
        let key = name.into();
        EffAtom {
            effect_len: key.len(),
            key,
        }
    }
    pub(super) fn instance(effect: &str, args: &[Ty]) -> EffAtom {
        EffAtom {
            key: fmt_effect(effect, args),
            effect_len: effect.len(),
        }
    }
    /// The instance `key` prints as (`Cell<Int>`): its effect ends at the first `<`.
    pub(super) fn printed(key: &str) -> EffAtom {
        EffAtom {
            effect_len: key.find('<').unwrap_or(key.len()),
            key: key.to_string(),
        }
    }
    pub(super) fn key(&self) -> &str {
        &self.key
    }
    pub(super) fn effect(&self) -> &str {
        &self.key[..self.effect_len]
    }
}

impl fmt::Display for EffAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.key)
    }
}

impl fmt::Display for Atom {
    /// As a capability bound's row writes it (`Atom::spelled`): a wildcard in bound notation,
    /// `names any` or `names except {E, …}`, then ` ground {g, …}` when it admits fewer than
    /// every ground atom (`names any ground {}`); a ground atom by its name.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Atom::Rest { .. } => self.spelled().fmt(f),
            Atom::Ground(g) => f.write_str(g.name()),
            Atom::Named(n) => f.write_str(n.key()),
        }
    }
}

impl Atom {
    /// The atom written row atom `a` stands for: a name by `Atom::row`; a wildcard with the
    /// effects its `except` names as the ops they declare (`Names::ops_of`, as a bound's
    /// `names except` holds them), and the ground atoms it admits.
    pub(super) fn written(a: &BoundRowAtom, env: &(impl Effects + ?Sized)) -> Atom {
        match a {
            BoundRowAtom::Name(n) => Atom::row(n),
            BoundRowAtom::Rest { except, ground } => Atom::Rest {
                except: Names::ops_of(except.iter().flatten().map(String::as_str), env),
                ground: ground.map_or(Ground::ALL, GroundSpec::admitted),
            },
        }
    }

    /// The row atom this atom is written as, which `Atom::written` reads back: a wildcard's
    /// `ground` only when it admits fewer than every ground atom.
    pub(super) fn spelled(&self) -> BoundRowAtom {
        match self {
            Atom::Rest { except, ground } => BoundRowAtom::Rest {
                except: (!except.is_empty()).then(|| except.iter().cloned().collect()),
                ground: (*ground != Ground::ALL).then_some(GroundSpec {
                    except: false,
                    atoms: *ground,
                }),
            },
            Atom::Ground(g) => BoundRowAtom::Name(g.name().to_string()),
            Atom::Named(n) => BoundRowAtom::Name(n.key().to_string()),
        }
    }
}

/// A printed row read back (`{a, names any ground {halt}}`, an interface's cause line), its
/// atoms as `Atom::spelled` wrote them: a wildcard's `except` already holds declaring effects.
pub(super) fn parse_row(s: &str) -> Option<BTreeSet<Atom>> {
    /// Names as printed: each effect stands for itself.
    struct Printed;
    impl Effects for Printed {
        fn effect(&self, _: &str) -> Option<&crate::syntax::EffectDecl> {
            None
        }
        fn effect_count(&self) -> usize {
            0
        }
    }
    let row = crate::syntax::parse_row_text(s)?;
    Some(row.iter().map(|a| Atom::written(a, &Printed)).collect())
}

/// Ground atoms `g` as row atoms.
pub(super) fn ground_atoms(g: Ground) -> impl Iterator<Item = Atom> {
    g.iter().map(Atom::Ground)
}

/// The clause rows bound `b` admits, as a capability bound's row (`Narrowing::Row`): its
/// `names only` effects and ground atoms, or the wildcard of its open names and its ground
/// atoms.
pub(super) fn bound_row(b: &Bound) -> BTreeSet<Atom> {
    match &b.names {
        Names::Only(s) => (s.iter().map(|e| Atom::named(e.as_str())))
            .chain(ground_atoms(b.ground))
            .collect(),
        Names::Any => BTreeSet::from([Atom::Rest {
            except: BTreeSet::new(),
            ground: b.ground,
        }]),
        Names::Except(s) => BTreeSet::from([Atom::Rest {
            except: s.clone(),
            ground: b.ground,
        }]),
    }
}

/// Whether a supplied clause row `s` is within a bound's row `b`.
pub(super) fn row_within(s: &BTreeSet<Atom>, b: &BTreeSet<Atom>) -> bool {
    s.iter().all(|a| b.iter().any(|x| x.admits(a)))
}

/// Whether bound `b` admits row atom `a` (`bound::Bound::admits`): an effect atom as every op
/// of its effect, a ground atom by `ground`, a wildcard when all it admits is within `b`.
pub(super) fn bound_admits(b: &Bound, a: &Atom, env: &(impl Effects + ?Sized)) -> bool {
    match a {
        Atom::Named(n) => b.admits(Charge::Effect(n.effect()), env),
        Atom::Ground(g) => b.admits(Charge::Ground(*g), env),
        Atom::Rest { except, ground } => {
            let names = match except.is_empty() {
                true => Names::Any,
                false => Names::Except(except.clone()),
            };
            (Bound {
                names,
                ground: *ground,
                edges: b.edges,
            })
            .within(b)
        }
    }
}

/// Whether `b`'s names and ground atoms are within `o`'s: a callback type's envelope
/// subtyping (`fn() env B <: fn() env B'` when `B within B'`), whose edges R-Envelope holds
/// with R-Edge's.
pub(super) fn within_ignoring_edges(b: &Bound, o: &Bound) -> bool {
    b.names.within(&o.names) && b.ground.subset(o.ground)
}
