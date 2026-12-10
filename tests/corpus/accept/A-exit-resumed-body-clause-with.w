// corpus.md §5.K.25 A-exit-resumed-body-clause-with ✅ an exit out of a resumed body runs the `finally` of a `with` its clause installed around `resume` as cleanup, and stays an exit until the clause's own `with`
// `Lg` is installed by the clause, so the exit unwinds its `with` too, then `H`'s, and returns 3 from `f` (W-Exit clause 6). Turning the exit back into one at `Lg`'s `with` would let the clause catch the `return` as its own and `f` go on after the `with` (kills `src/interp.rs:5608: replace match guard u.target == inst with true in M::unwind`).
//~ OUTCOME value 3
//~ TRACE inner fin, fin
effect L { tail op log() -> Unit; }
handler Lg for L { tail log() { () } finally { event("inner fin") } }
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { with l = Lg { l.log(); let r = resume k(()); event("after"); r } }
    finally { event("fin") }
}
fn f[al: Alloc]() -> Int { let x = with h = H[al](0) { h.park(); return 3 }; event("after with"); x +% 1 }
fn main[al: Alloc]() -> Int { f[al]() }
