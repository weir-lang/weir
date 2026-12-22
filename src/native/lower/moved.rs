//! Which fields of `self` a `drop` block has moved out where it ends (core.md R-With clause 12:
//! each is a local of the block, joined at branches like one). A field moved or stored anywhere
//! gets a flag, set where that happens; once the block is lowered its paths say whether the
//! field's own glue runs on all of them, on none, or as the flag says, and only then does the
//! flag stay in the code.

use super::*;
use crate::native::visit;

/// What the paths into a point did last to a field: a set of the ways below.
type Last = u8;
/// Nothing: it is as the function was entered.
const ENTRY: Last = 1;
const MOVED: Last = 2;
const STORED: Last = 4;
/// It was lent to a `with` body, which sets the flag through its address.
const LENT: Last = 8;

/// Whether a field is still in `self` where the `drop` block has ended.
pub(super) enum FieldAt {
    Held,
    Moved,
    /// Moved where this flag is set.
    Either(LocalId),
}

/// What a `with` body in a `drop` block does to a field's flag.
pub(super) enum BodyField {
    /// Every end of the body leaves the field so (`true`: moved).
    Sets(bool),
    /// The body takes the flag's address, as its next parameter.
    ByAddress,
}

fn flag_place(flag: LocalId) -> Place {
    Place::local(flag, MirTy::Bool)
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// The `drop` block moves field `f` of `self`, of type `ty`, out here (`moved`), or stores
    /// it again. A field with nothing to destroy has no flag.
    pub(super) fn note_self_field(&mut self, f: &str, ty: &Ty, moved: bool) {
        if self.drop_self.is_some() && self.cx.needs_destroy_call(ty) {
            self.set_field_flag(f, moved);
        }
    }

    pub(super) fn set_field_flag(&mut self, f: &str, moved: bool) {
        let flag = self.field_flag(f);
        self.assign(flag_place(flag), Rvalue::Use(Operand::Bool(moved)));
    }

    /// The address of `f`'s flag, for a `with` body that sets it on some of its paths.
    pub(super) fn field_flag_addr(&mut self, f: &str) -> Operand {
        let flag = self.field_flag(f);
        self.addr_of_place(flag_place(flag))
    }

    fn field_flag(&mut self, f: &str) -> LocalId {
        if let Some((_, l)) = self.field_flags.iter().find(|(n, _)| n == f) {
            return *l;
        }
        let l = self.new_local(MirTy::Bool);
        self.field_flags.push((f.to_string(), l));
        l
    }

    /// Whether field `f` is still in `self` in block `end`, where the `drop` block has ended.
    pub(super) fn field_at(&mut self, f: &str, end: BlockId) -> FieldAt {
        let Some(&(_, flag)) = self.field_flags.iter().find(|(n, _)| n == f) else {
            return FieldAt::Held;
        };
        let last = self.last_at(flag, |i, _| i == end.0 as usize);
        if last == MOVED || last & (MOVED | LENT) == 0 {
            self.drop_flag_stores(flag);
            return match last {
                MOVED => FieldAt::Moved,
                _ => FieldAt::Held,
            };
        }
        let held = Rvalue::Use(Operand::Bool(false));
        (self.blocks[0].stmts).insert(0, MirStmt::Assign(flag_place(flag), held));
        FieldAt::Either(flag)
    }

    /// What this function, a `with` body in a `drop` block, does to each field's flag, its code
    /// lowered; the flags it takes by address become its last parameters, in this order.
    pub(super) fn body_fields(&mut self) -> Vec<(String, BodyField)> {
        let mut out = Vec::new();
        for (f, flag) in std::mem::take(&mut self.field_flags) {
            let ends = |_, b: &BasicBlock| matches!(b.term, Terminator::Return { .. });
            let does = match self.last_at(flag, ends) {
                0 | ENTRY => {
                    self.drop_flag_stores(flag);
                    continue;
                }
                last @ (MOVED | STORED) => {
                    self.drop_flag_stores(flag);
                    BodyField::Sets(last == MOVED)
                }
                _ => {
                    let at = Place::deref(self.add_param(MirTy::Ptr), MirTy::Bool);
                    for s in self.blocks.iter_mut().flat_map(|b| &mut b.stmts) {
                        if let MirStmt::Assign(p, rv) = s {
                            if let Rvalue::AddrOf(lent) = rv
                                && lent.local == flag
                            {
                                *lent = at.clone();
                            }
                            if p.local == flag {
                                *p = at.clone();
                            }
                        }
                    }
                    BodyField::ByAddress
                }
            };
            out.push((f, does));
        }
        out
    }

    /// What the paths through the blocks `at` picks did last to `flag`, at those blocks' ends;
    /// empty where no path reaches one.
    fn last_at(&self, flag: LocalId, at: impl Fn(usize, &BasicBlock) -> bool) -> Last {
        let sets = |b: &BasicBlock| {
            (b.stmts.iter().rev()).find_map(|s| match s {
                MirStmt::Assign(p, Rvalue::Use(Operand::Bool(moved))) if p.local == flag => {
                    Some(if *moved { MOVED } else { STORED })
                }
                MirStmt::Assign(_, Rvalue::AddrOf(p)) if p.local == flag => Some(LENT),
                _ => None,
            })
        };
        let mut into: Vec<Last> = vec![0; self.blocks.len()];
        let mut work = vec![(0, ENTRY)];
        let mut out = 0;
        while let Some((i, last)) = work.pop() {
            if into[i] | last == into[i] {
                continue;
            }
            into[i] |= last;
            let b = &self.blocks[i];
            let last = sets(b).unwrap_or(into[i]);
            if at(i, b) {
                out |= last;
            }
            let resumed = match b.term {
                Terminator::Suspend { resume } => Some(resume),
                _ => None,
            };
            let next = visit::successors(&b.term).into_iter().chain(resumed);
            work.extend(next.map(|n| (n.0 as usize, last)));
        }
        out
    }

    /// Nothing reads `flag`: its stores leave the code.
    fn drop_flag_stores(&mut self, flag: LocalId) {
        for b in &mut self.blocks {
            (b.stmts).retain(|s| !matches!(s, MirStmt::Assign(p, _) if p.local == flag));
        }
    }
}
