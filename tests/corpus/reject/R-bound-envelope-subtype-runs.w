// corpus.md §5.J R-bound-envelope-subtype-runs ❌ R-Envelope: R-bound-envelope-subtype with a closure that writes to the root `Stdout` it captures
// `outer` passes its unlimited callback `g` on for `inner`'s `fn() within names only {}`: the closure is handed on as that type, so it carries the envelope (R-Envelope clause 12, the tightest it was handed as) and each call of it is an extent within `names only {}` (decision 7110). Unchecked, `effect-row` fires at the write.
//~ ERROR R-Envelope @6
//~ UNCHECKED violation effect-row
fn inner(f: fn() -> Int within names only {}) -> Int { f() }
fn outer(g: fn() -> Int) -> Int { inner(g) }
fn main[o: Stdout]() -> Int { outer(|| -> Int { o.write("hi\n"); 1 }) }
