// corpus.md §5.P R-bound-two-migrating-causes ❌ R-Bound

// As A-bound-two-migrating-causes with `WorkStealing` supplied for `b`: either capability could remove the failure only together with the other, both are `any`, and the diagnostic names `b: any` with its provenance (R-Migrate at `both[a, b]()`). Unchecked, `r` is read on another thread (migration monitor). As A-bound-two-migrating-causes with `WorkStealing` supplied for `b` only: narrowing `a` alone would not remove the failure, so both are `any`, and `w` is R-Bound with the constraint named; unchecked, `r` is read on another thread.
//~ ERROR R-Bound @8
//~ UNCHECKED violation migration
fn both[a: Io, b: Io]() -> Unit { a.readable(); b.readable() }
fn f[a: Io, b: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); both[a, b]() on_abort { destroy r }; let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { with l = LocalExecutor { with w = WorkStealing { f[l, w, al, fr](1) } } }
