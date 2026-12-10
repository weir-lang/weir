// corpus.md §5.J R-bound-callback-cap-names ❌ R-Envelope: a callback type declares a `Stdout` capability parameter its envelope `names only {}` excludes
// The closure performs each op of its capability parameter's effect on what its caller supplies, from outside the closure, so the envelope's names admit the parameter's effect, as a limited function's admit its declared capabilities (R-Residual); the type is rejected where it is written, whatever is supplied. The closure handed for `f` carries `f`'s envelope, so its call is an extent within `names only {}` (decision 7110): unchecked, `effect-row` fires at `c.write`, which before the monitor saw callbacks printed `hi` (BoundHunt v05).
//~ ERROR R-Envelope @5
//~ UNCHECKED violation effect-row
fn run[o: Stdout](f: fn[c: Stdout]() -> Int within names only {}) -> Int { f[o]() }
fn main[o: Stdout]() -> Int { run[o](fn[c: Stdout] || -> Int { c.write("hi\n"); 1 }) }
