// corpus.md §5.U R-break-resumed-body-drop ❌ R-Bound
// R-exit-resumed-body-linear with `break` to a loop outside the `with` and a needs-drop `g` the clause destroys after `resume`: the exit skips the `destroy`. Unchecked, `g` is still owned when the clause's frame goes.
//~ ERROR R-Bound @10
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("drop") }
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { let g = G { n: 1 }; let r = resume k(()); destroy g; r }
}
fn main[al: Alloc]() -> Int { loop { with h = H[al](0) { h.park(); break 7 }; event("unreached") } }
