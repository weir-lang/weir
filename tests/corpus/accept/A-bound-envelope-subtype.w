// corpus.md §5.J A-bound-envelope-subtype ✅ a callback whose envelope is `names only {} ground {}` is passed on for one whose envelope is `names only {} ground {diverge}`
// `fn() within B` is a subtype of `fn() within B'` when `B` is within `B'` (R-Envelope, generalised): what the caller's closure was held to, the narrower envelope, is within what `inner` assumes.
//~ OUTCOME value 1
fn inner(f: fn() -> Int within names only {} ground {diverge}) -> Int { f() }
fn outer(g: fn() -> Int within names only {} ground {}) -> Int { inner(g) }
fn main() -> Int { outer(|| -> Int { 1 }) }
