// corpus.md §5.F R-bound-migrates-kept-body ❌ R-Migrate (a helper that declares `io: Io migrates` but holds an `Rc` across `io.readable()`: inference may not narrow `io` to `any`, so the failure is the body's)

// As R-migrate-callee, whose helper declares nothing and gets the inferred bound `io: any` (R-Bound at the call supplying `WorkStealing`). Here the written `migrates` keeps `any` out of the bound (decision 636): the failure's event fact is kept, its state fact (`c: Rc`) is fixed, so it is a body diagnostic in `helper` (migration monitor). `main` calls `helper` directly: the child it ran in before was incidental.
//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
fn helper[io: Io migrates, alloc: Alloc, fr: Free]() -> Unit { let c = rc[alloc](1); io.readable() on_abort { destroy c }; let x = *c; destroy c; () }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing { helper[io, alloc, fr]() }
}
