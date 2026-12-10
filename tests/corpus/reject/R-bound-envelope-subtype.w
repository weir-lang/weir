// corpus.md §5.J R-bound-envelope-subtype ❌ R-Envelope: a callback whose envelope admits every op is passed on for one whose envelope is `names only {}`
// `fn() within B` is a subtype of `fn() within B'` only when `B` is within `B'` (R-Envelope, generalised): `outer`'s callers' closures were held to nothing `inner` may assume. The `effect-row` monitor limits no callback by its type (core.md §8.22, not observed).
//~ ERROR R-Envelope @5
fn inner(f: fn() -> Int within names only {}) -> Int { f() }
fn outer(g: fn() -> Int) -> Int { inner(g) }
fn main() -> Int { outer(|| -> Int { 1 }) }
