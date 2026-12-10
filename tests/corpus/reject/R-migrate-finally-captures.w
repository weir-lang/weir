// corpus.md §5.O.5 R-migrate-finally-captures ❌ R-Migrate

// R-Migrate's suspension state includes "the capture sets of pending cleanup", but the `finally` of an enclosing `with` was not counted: its handler state (here an `Rc`) moves with the task (§8.12). Each enclosing `with` of the code unit now records what its `finally` captures (`Ctx::cleanups`), checked at every `strict` point of its body. Migration monitor. `G`'s `finally` runs after the body has moved the task, and reads `self.c: Rc[Int]`.
//~ ERROR R-Migrate @9
effect X { tail op x() -> Unit; }
handler G[fr: Free[heap]](c: Rc[heap] Int) for X shared { tail x() { () } finally { let v = *self.c; let d = self.c; destroy d; () } }
fn main[alloc: Alloc, fr: Free[heap]]() -> Unit {
    with g = G[fr](rc[alloc](1)) {
        with io = WorkStealing { io.readable() }
    }
}
//| effect X { tail op x() -> Unit; }
//| handler G[fr: Free[heap]](c: Rc[heap] Int): shared for X { tail x() { () } finally { let v = *self.c; let d = self.c; destroy d; () } }
//| fn main[alloc: Alloc, fr: Free[heap]]() -> Unit {
//|     with g = G[fr](rc[alloc](1)) {
//|         with io = WorkStealing { io.readable() }
//|     }
//| }
