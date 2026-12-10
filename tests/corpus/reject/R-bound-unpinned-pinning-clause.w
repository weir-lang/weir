// corpus.md §5.F R-bound-unpinned-pinning-clause ❌ R-Bound (`h: Run unpinned` declared; `R`'s `run` holds an `Rc` while it runs its callback, so supplying it is R-Bound at the call)

// The helper's callback suspends on `WorkStealing` inside `h.run`; `unpinned` admits only handlers whose clauses hold nothing that may not move while they run a callback argument (decision 636). R-migrate-callback-held-clause is the same program with the perform in `main` (migration monitor).
//~ ERROR R-Bound @9
//~ UNCHECKED violation migration
effect Run { tail op run(g: fn() -> Unit) -> Int; }
handler R[alloc: Alloc, fr: Free] for Run shared { tail run(g: fn() -> Unit) { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x } }
fn helper[h: Run unpinned, io: Io migrates]() -> Int { h.run(|| -> Unit { io.readable() }) }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { with h = R[alloc, fr] { helper[h, io]() } } }
