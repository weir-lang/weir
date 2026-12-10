// corpus.md §5.K.6 R-abort-value-owner-region ❌ R-HandOut

// A `fallible` clause's `abort` value names the region of its owner parameter, which the abort ends (decision 261; a hand-out, R-HandOut clause 2, since decision 3660). Region-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Ask { fallible op ask(a: Arena) -> Int; }
handler H for Ask { fallible ask(a: Arena) { abort(alloc_ref(a, P { x: 3 })) } }
fn main[al: Alloc]() -> Int {
    let r = with b = H { let n = b.ask(arena[al]()); loop { () } };
    r.x
}
