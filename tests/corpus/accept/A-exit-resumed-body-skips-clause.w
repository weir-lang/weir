// corpus.md §5.U A-exit-resumed-body-skips-clause ✅ W-Exit
// The clause owes nothing across `resume`, so a body that exits past the `with` after suspending is accepted; the exit skips the clause's code after `resume`, runs `finally` and returns 42 from `f`, not as the `with`'s value (W-Exit clause 6).
//~ OUTCOME value 42
//~ TRACE park, body returns, fin
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { event("park"); let r = resume k(()); event("clause after resume"); r +% 1000 }
    finally { event("fin") }
}
fn f[al: Alloc]() -> Int { let x = with h = H[al](0) { h.park(); event("body returns"); return 42 }; event("after with"); x +% 1 }
fn main[al: Alloc]() -> Int { f[al]() }
