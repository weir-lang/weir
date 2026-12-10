// corpus.md §5.O.7 R-migrate-callback-held-param-reassigned ❌ R-Migrate, W-ExplicitDrop `fn run(x: &Int, y: &Int, g: fn() -> Unit) -> Int { x = y; let p = &x; g(); **p }`, called with `x` pointing into an `Rc[heap]` that is destroyed after `run` returns, and a closure that suspends on `WorkStealing`: the `Rc` is held across the suspension

// The `Rc` the caller destroys after `run` is live across `run`'s suspension, so `R-Migrate` rejects it; its destroy is also not on the abort path of `run`, so `W-ExplicitDrop` joins.
//~ ERROR R-Migrate @8
//~ ERROR W-ExplicitDrop @8
struct P: forget { v: Int }
fn run(x: &Int, y: &Int, g: fn() -> Unit) -> Int { x = y; let p = &x; g(); **p }
fn main[al: Alloc, fr: Free]() -> Int { let c = rc[al](P { v: 1 }); let d = 2; with io = WorkStealing { let v = run(&(*c).v, &d, || -> Unit { io.readable() }); destroy c; v } }
