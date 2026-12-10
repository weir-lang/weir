// corpus.md §5.O.5 R-migrate-closure-borrow-into-rc ❌ R-Migrate

// As R-migrate-borrow-into-rc, with `let f = || -> Int { *r };` live across `io.readable()` and called after it: the closure's captures are portable by type, and its origins reach the `Rc`. Migration monitor.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct P: forget { v: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](P { v: 1 });
        let r = &(*c).v;
        let f = || -> Int { *r };
        io.readable() on_abort { destroy c };
        let v = f(); destroy c; v
    }
}
