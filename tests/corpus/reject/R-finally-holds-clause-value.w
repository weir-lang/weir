// corpus.md §5.O.8 R-finally-holds-clause-value ❌ R-Edge

// `handler H[t: Throw] for E { raise go() { L {} } finally { t.throw("fin") } }` with `let l = with h = H[t] { h.go() }; discard l`: the body is `!`, so the `with`'s value is the `raise` clause's linear `L`. `finally` throws while that value is held; R-Edge held it at the body's type `!` and saw nothing owed (decision 129). Linear monitor. The body is `!` (`h.go()` raises), so the `with`'s value is the `raise` clause's linear `L`, held while `finally` throws; R-Edge holds the `with`'s value at the answer type, not the body's.
//~ ERROR R-Edge @10
//~ UNCHECKED violation linear
struct L: linear {}
effect E { raise op go() -> Unit; }
handler H[t: Throw] for E { raise go() { L {} } finally { t.throw("fin") } }
fn main[t: Throw]() -> Unit {
    let l = with h = H[t] { h.go() };
    discard l
}
