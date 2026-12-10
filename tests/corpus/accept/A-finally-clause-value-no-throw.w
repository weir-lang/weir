// corpus.md §5.O.8 A-finally-clause-value-no-throw ✅ As R-finally-holds-clause-value with `finally { event("fin") }`

// nothing aborts while the value is held. Value `()`, trace `fin`. As R-finally-holds-clause-value with a `finally` that takes no A edge: the held linear value is consumed after the `with`.
//~ OUTCOME value ()
//~ TRACE fin
struct L: linear {}
effect E { raise op go() -> Unit; }
handler H for E { raise go() { L {} } finally { event("fin") } }
fn main() -> Unit {
    let l = with h = H { h.go() };
    discard l
}
