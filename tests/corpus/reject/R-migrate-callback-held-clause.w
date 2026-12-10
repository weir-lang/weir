// corpus.md §5.O.7 R-migrate-callback-held-clause ❌ R-Migrate

// `tail run(g: fn() -> Unit) { let r = rc[alloc](1); g(); *r }` performed as `h.run(|| -> Unit { io.readable() })` under `WorkStealing`. `R`'s signature records that the clause of `run` holds state that may not move while it runs its callback argument (`OpMigration::pins_args`), and the perform site checks the closure (migration monitor). A clause holds an `Rc` across its call of its callback argument, and the closure performed with suspends on `WorkStealing` (`R`'s signature records the op).
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect Run { tail op run(g: fn() -> Unit) -> Int; }
handler R[alloc: Alloc, fr: Free] for Run shared { tail run(g: fn() -> Unit) { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x } }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { with h = R[alloc, fr] { h.run(|| -> Unit { io.readable() }) } } }
