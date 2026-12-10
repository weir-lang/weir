// corpus.md §5.U R-exit-resumed-body-linear ❌ R-Bound
// `return 42` leaves a body the `once` clause resumed, so the clause's code after `resume` (`eat(t)`) never runs (W-Exit clause 6). `H` holds linear `t` unguarded across `resume`, so its resume envelope has no A, and a body that may suspend on `H` and exits past the `with` is R-Bound there. Unchecked, `t` dies unconsumed.
//~ ERROR R-Bound @12
//~ UNCHECKED violation linear
struct T: linear { v: Int }
fn eat(t: T) -> Unit { event("eaten"); discard t }
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { let t = T { v: 1 }; let r = resume k(()); eat(t); r }
    finally { event("fin") }
}
fn f[al: Alloc]() -> Int { let x = with h = H[al](0) { h.park(); return 42 }; event("after with"); x +% 1 }
fn main[al: Alloc]() -> Int { f[al]() }
