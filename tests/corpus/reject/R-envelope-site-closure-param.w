// corpus.md §5.K.7 R-envelope-site-closure-param ❌ W-FnValue: a closure parameter typed `fn() -> Int within soft` cannot be an envelope site (decision 7160)
// Closures take no callbacks, so a closure's parameter is never a place a closure meets `fn(…) within B` (R-Envelope clause 12). Unchecked, the interpreter binds the parameter with its envelope and `effect-row` fires at the extern call.
//~ ERROR W-FnValue @8
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {} ground {heap, block, halt};
fn main() -> Int {
    let g = |f: fn() -> Int within soft| -> Int { f() };
    g(|| -> Int { poke(1) })
}
