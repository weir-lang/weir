// corpus.md §5.O.7 R-migrate-callback-held-clause-frame ❌ R-Migrate

// `tail run(x: &Int, g: fn() -> Unit) { g(); *x }`, performed with `&(*c).v` (`c` an `Rc`) and a closure that suspends on `WorkStealing`. The clause holds its borrow argument across its call of its callback argument. The perform site cannot see the frame's portability, so the op pins its callback argument (`OpMigration::pins_args`) (migration monitor).
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
struct P: forget { v: Int }
effect Run { tail op run(x: &Int, g: fn() -> Unit) -> Int; }
handler R for Run shared { tail run(x: &Int, g: fn() -> Unit) { g(); *x } }
fn main[alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](P { v: 1 }); let x = with io = WorkStealing { with h = R { h.run(&(*c).v, || -> Unit { io.readable() }) } }; destroy c; x }
