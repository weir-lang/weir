// corpus.md §5.O.7 R-migrate-callback-held-arg ❌ R-Migrate

// `fn run(x: &Int, g: fn() -> Unit) -> Int { g(); *x }` called with `&(*c).v`, `c` an `Rc`, and a closure that suspends on `WorkStealing`. `run` holds its borrow parameter across the call of `g`, so the argument's storage moves (migration monitor).
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
struct P: forget { v: Int }
fn run(x: &Int, g: fn() -> Unit) -> Int { g(); *x }
fn main[alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](P { v: 1 }); let x = with io = WorkStealing { run(&(*c).v, || -> Unit { io.readable() }) }; destroy c; x }
