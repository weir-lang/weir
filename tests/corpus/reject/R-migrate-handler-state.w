// corpus.md §5.K.12 R-migrate-handler-state ❌ R-Migrate
//~ ERROR R-Migrate @5
// `handler Hop(c: Rc[heap] Int) for Io strict`: `migrate()` moves the handler's fields too (migration monitor); the `finally` reads the state after the body's suspension points.
handler Hop[fr: Free[heap]](c: Rc[heap] Int) for Io strict { once readable() cont k { migrate(); let x = *self.c; resume k(()) } finally { let d = self.c; destroy d } }
fn main[alloc: Alloc, fr: Free[heap]]() -> Int { with io = Hop[fr](rc[alloc](1)) { io.readable() }; 0 }
