// corpus.md §5.K.6 R-abort-value-local-owner-region ❌ R-HandOut

// A `fallible` clause's `abort` value names the region of an arena the clause binds, which the abort ends (decision 261; a hand-out, R-HandOut clause 2, since decision 3660). Region-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Ask { fallible op ask() -> Int; }
handler H[al: Alloc] for Ask { fallible ask() { let a = arena[al](); abort(alloc_ref(a, P { x: 3 })) } }
fn main[al: Alloc]() -> Int {
    let r = with b = H[al] { let n = b.ask(); loop { () } };
    r.x
}
