// corpus.md §5.K.15 R-migrate-clause-self-borrow ❌ R-Migrate
//~ ERROR R-Migrate @5
// A `tail` clause holds `&self.n` across a migration: a borrow of handler state is only as portable as all of its fields, and `c` is an `Rc` (excl handler, so no shared-receiver Mode relief); unchecked, the run ends in an outcome, so there is no UNCHECKED line. (kills `src/check/edges.rs:810:18: replace match guard l.kind == LocalKind::SelfState with false in Checker<'p>::shallow_portable`)
effect T { tail op t() -> Int; }
handler H[fr: Free[heap]](c: Rc[heap] Int, n: Int) for T { tail t() { let y = &self.n; with io = WorkStealing { io.readable() }; *y } finally { let d = self.c; destroy d } }
fn main[alloc: Alloc, fr: Free[heap]]() -> Int { with h = H[fr](rc[alloc](1), 2) { h.t() } }
//| handler H[fr: Free[heap]](c: Rc[heap] Int, n: Int) for T { tail t() { let y = &self.n; with io = WorkStealing { io.readable() }; *y } finally { let d = self.c; destroy d } }
