// corpus.md §5.J R-bound-callback-cap-row ❌ R-Bound: a callback whose envelope is `ground {halt, diverge}` is supplied the root `Alloc` for its capability parameter
// At `f[al]()` the capability supplied for the callback's `c` is handed to the closure its caller supplied, which runs it inside its envelope: its clause row is held to the envelope as at a limited callee's call (R-BoundSupply). `run`'s `al` has an inferred bound, so the row narrows to the envelope's and `main`'s supply of the root heap, `{heap, block, halt}`, misses it (R-Bound at the capability argument). Unchecked, `effect-row` fires where the closure allocates on the root heap inside its envelope (decision 7110; before it, the run ended `value 1`, BoundHunt v08).
//~ ERROR R-Bound @7
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn run[al: Alloc](f: fn[c: Alloc]() -> Int within ground { halt, diverge } edges { A }) -> Int { f[al]() }
fn main[al: Alloc]() -> Int { run[al](fn[c: Alloc] || -> Int { let v = new[c] V { x: 1 }; let r = v.x; forget v; r }) }
//| fn run(f: fn() -> Int within ground { halt, diverge } edges { A } with Alloc) -> Int with Alloc { f() }
