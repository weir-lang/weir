// corpus.md §5.K.208 R-residual-callee-callback-edge ❌ R-Envelope: R-residual-block-callback-edge through a callee `within q`: the function hands it a closure calling the callback, which throws
//~ ERROR R-Envelope @7
//~ UNCHECKED violation effect-row
limit q = names any edges {};
fn i(f: fn() -> Int) -> Int within q { f() }
fn h(f: fn() -> Int) -> Int { i(|| -> Int { f() }) }
fn main[t: Throw]() -> Int { h(|| -> Int { t.throw("m"); 1 }) }
