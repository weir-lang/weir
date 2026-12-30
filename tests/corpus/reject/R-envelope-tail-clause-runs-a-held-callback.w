// corpus.md §5.K.208 R-envelope-tail-clause-runs-a-held-callback ❌ R-Envelope, R-Held: a `tail` clause runs the callback that the op's signature says is `held`
// Found by breaking the self-hosted check: without what `is_held` (envelope.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Envelope @7
//~ ERROR R-Held @7
//~ UNCHECKED outcome
effect Go { tail op go(f: held fn() -> Int) -> Int; }
handler H for Go { tail go(f: fn() -> Int) { f() } }
fn main() -> Int { with h = H { h.go(|| -> Int { 3 }) } }
