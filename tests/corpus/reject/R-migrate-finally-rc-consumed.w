// corpus.md §5.O.5 R-migrate-finally-rc-consumed ❌ R-Migrate (verdict moved from A-migrate-finally-unread: `Rc` is needs-drop, so `finally` must consume the handler's `Rc`, which reads it after the migrating suspension) Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `A-migrate-finally-unread` with `G(c: Rc[_] Int, n: Int)`. An `Rc` is never dropped implicitly (W-ExplicitDrop), so `finally` must `destroy` the field, which reads it; `io.readable` in the body suspends under `WorkStealing` and the `finally` that runs after it reads the non-portable `self.c` (migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect X { tail op x() -> Unit; }
handler G[fr: Free](c: Rc[_] Int, n: Int) for X shared { tail x() { () } finally { let m = self.n; let c = self.c; destroy c; () } }
fn main[alloc: Alloc, fr: Free]() -> Unit { with mv = WorkStealing {
    with g = G[fr](rc[alloc](1), 2) {
        shield { mv.readable() }
    }
} }
//| handler G[fr: Free](c: Rc[_] Int, n: Int): shared for X { tail x() { () } finally { let m = self.n; let c = self.c; destroy c; () } }
