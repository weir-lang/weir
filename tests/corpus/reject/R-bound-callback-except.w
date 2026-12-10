// corpus.md §5.J R-bound-callback-except ❌ R-Envelope: the closure supplied for a callback whose envelope is `names except {Net}` performs a `Net` op
// A callback type's envelope is a limit (R-Envelope, generalised): the closure supplied at each call is held to its names and ground atoms, as to its edges. `in_tx` itself is unlimited. Unchecked, `effect-row` fires at `net.get`: the closure carries the envelope it was handed as (decision 7110).
//~ ERROR R-Envelope @9
//~ UNCHECKED violation effect-row
effect Net { tail op get(k: Int) -> Int; }
handler N for Net { tail get(k: Int) { k } }
fn in_tx(f: fn(Int) -> Int within names except {Net}) -> Int { f(1) }
fn main() -> Int {
    with net = N { in_tx(|t: Int| -> Int { net.get(t) }) }
}
