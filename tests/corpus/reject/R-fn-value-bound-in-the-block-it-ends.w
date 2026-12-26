// corpus.md §5.K.207 R-fn-value-bound-in-the-block-it-ends ❌ W-FnValue: a block binds a callback to a name and ends in that name; the closure bound to one there is its code (`own`)
// Found by selfhost/fuzz (7301216): the self-hosted check took every name a block binds for a closure literal's.
//~ ERROR W-FnValue @5
//~ UNCHECKED outcome
fn run(g: fn() -> Unit) -> Unit { let d = { let z = g; z }; d() }
fn own() -> Unit { let d = { let z = || -> Unit { () }; let y = z; y }; d() }
fn main() -> Unit { own(); run(|| -> Unit { () }) }
