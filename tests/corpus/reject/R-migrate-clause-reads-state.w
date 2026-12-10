// corpus.md §5.O.5 R-migrate-clause-reads-state ❌ R-Migrate

// A `tail` clause migrates (`with io = WorkStealing { io.readable() }`) and then reads `*self.c` with `c: Rc[heap] Int`: the handler state later code of the clause reads is part of the suspension state. Migration monitor.
//~ ERROR R-Migrate @6
effect T { tail op t() -> Int; }
handler H[fr: Free[heap]](c: Rc[heap] Int) for T shared { tail t() { with io = WorkStealing { io.readable() }; *self.c } finally { let c = self.c; destroy c } }
fn main[alloc: Alloc, fr: Free[heap]]() -> Int { with h = H[fr](rc[alloc](1)) { h.t() } }
