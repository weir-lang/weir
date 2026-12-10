// corpus.md §5.O.7 R-migrate-callback-held-closure-param ❌ R-Envelope, R-Migrate

// `let k = |x: &Int| -> Int { g(); *x }; let c = rc[alloc](P { v: 1 }); let x = k(&(*c).v); destroy c; x` inside `run[alloc, fr](g)`, with `g` suspending on `WorkStealing`. A closure that holds its own borrow parameter across a call of the enclosing function's callback counts its referent as held across a migration point (`holds_params`), and the argument points into an `Rc` (migration monitor).
//~ ERROR R-Envelope @9
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
struct P: forget { v: Int }
fn run[alloc: Alloc, fr: Free](g: fn() -> Unit) -> Int { let k = |x: &Int| -> Int { g(); *x }; let c = rc[alloc](P { v: 1 }); let x = k(&(*c).v); destroy c; x }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { run[alloc, fr](|| -> Unit { io.readable() }) } }
