// corpus.md §5.K.208 R-residual-block-callback-edge ❌ R-Envelope: a function runs its callback in a block whose limit admits no edge, and the closure supplied throws
// The block's residual held the callback's names and ground atoms and left its edges to the envelope, which nothing narrowed: accepted, with `effect-row` at the throw. The limit now narrows the envelope (R-Residual clause 3), reported at the call.
//~ ERROR R-Envelope @7
//~ UNCHECKED violation effect-row
limit q = names any edges {};
fn h(f: fn() -> Int) -> Int { within q { f() } }
fn main[t: Throw]() -> Int { h(|| -> Int { t.throw("m"); 1 }) }
