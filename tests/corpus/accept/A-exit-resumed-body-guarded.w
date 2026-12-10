// corpus.md §5.U A-exit-resumed-body-guarded ✅ W-Exit
// R-exit-resumed-body-linear with `t` guarded at `resume`: the exit leaves the `resume` as an abort past the `with` would, so the guard runs, then `finally`, and `f` returns 42 (W-Exit clause 6).
//~ OUTCOME value 42
//~ TRACE eaten, fin
struct T: linear { v: Int }
fn eat(t: T) -> Unit { event("eaten"); discard t }
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { let t = T { v: 1 }; let r = resume k(()) on_abort { eat(t) }; eat(t); r }
    finally { event("fin") }
}
fn f[al: Alloc]() -> Int { let x = with h = H[al](0) { h.park(); return 42 }; event("after with"); x +% 1 }
fn main[al: Alloc]() -> Int { f[al]() }
