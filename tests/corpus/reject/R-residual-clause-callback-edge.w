// corpus.md §5.K.208 R-residual-clause-callback-edge ❌ R-Envelope: R-residual-block-callback-edge in a clause: its op lets the callback abort, and the clause runs it in a block that admits no edge
//~ ERROR R-Envelope @6
//~ UNCHECKED violation effect-row
limit q = names any edges {};
effect Go { tail op go(f: fn() -> Int) -> Int; }
handler H for Go shared { tail go(f: fn() -> Int) { within q { f() } } }
fn main[t: Throw]() -> Int { with g = H { g.go(|| -> Int { t.throw("m"); 1 }) } }
