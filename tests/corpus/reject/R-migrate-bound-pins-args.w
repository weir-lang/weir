// corpus.md §5.O.7 R-migrate-bound-pins-args ❌ R-Bound

// `fn go[h: Run, io: Io]() -> Int { h.run(|| -> Unit { io.readable() }) }` infers `any` for `h`, which `R` does not satisfy. `R` never migrates, but its clause holds an `Rc` while it runs its callback argument (`pins_args` only) (migration monitor). `go` infers `any` for `h`: `R` never migrates, but its clause holds an `Rc` while it runs its callback argument (`pins_args` only), and `go` passes a closure that may migrate.
//~ ERROR R-Bound @9
//~ UNCHECKED violation migration
effect Run { tail op run(g: fn() -> Unit) -> Int; }
handler R[alloc: Alloc, fr: Free] for Run shared { tail run(g: fn() -> Unit) { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x } }
fn go[h: Run, io: Io]() -> Int { h.run(|| -> Unit { io.readable() }) }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { with h = R[alloc, fr] { go[h, io]() } } }
