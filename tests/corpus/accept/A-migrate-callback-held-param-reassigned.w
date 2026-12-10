// corpus.md §5.O.7 A-migrate-callback-held-param-reassigned ✅ `fn run(x: &Int, y: &Int, g: fn() -> Unit) -> Int { x = y; let p = &x; g(); **p }`, called with `x` pointing into an `affine` struct (non-portable) and a closure that suspends on `WorkStealing`

// What `run` holds across the call of `g` is `y`'s referent, a portable local, not `x`'s argument. Value 2.
//~ OUTCOME value 2
struct P: forget affine { v: Int }
fn run(x: &Int, y: &Int, g: fn() -> Unit) -> Int { x = y; let p = &x; g(); **p }
fn main() -> Int { let c = P { v: 1 }; let d = 2; with io = WorkStealing { run(&c.v, &d, || -> Unit { io.readable() }) } }
