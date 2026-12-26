// corpus.md §5.K.207 R-bound-callback-limit-by-an-alias ❌ R-BoundSupply: a callback parameter with a limit is bound to a second name and supplied, by that, a capability whose clause does more
// The limit is of the value, whatever its name.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
effect Log {
    tail op log(x: Int) -> Unit;
}
handler Loud[s: Stdout] for Log {
    tail log(x: Int) { s.write("log\n") }
}
fn run[s: Stdout](f: fn[c: Log]() -> Int within names only {Log} ground {diverge}) -> Int {
    let z__ = f;
    with q = Loud[s] { z__[q]() }
}
fn main[s: Stdout]() -> Int { run[s](fn[c: Log] || -> Int {
    c.log(1);
    1
}) }

