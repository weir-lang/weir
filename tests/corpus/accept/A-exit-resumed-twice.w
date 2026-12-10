// corpus.md §5.U A-exit-resumed-twice ✅ W-Exit
// The body suspends twice, so it runs on two nested clause frames when it returns: the exit leaves both `resume`s, running both guards innermost first, and `f` returns 7.
//~ OUTCOME value 8
//~ TRACE body, eaten 2, eaten 1
struct T: linear { v: Int }
fn eat(t: T) -> Unit { if t.v == 2 { event("eaten 2") } else { event("eaten 1") }; discard t }
effect E { once op park(n: Int) -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park(n: Int) cont k { let t = T { v: n }; let r = resume k(()) on_abort { eat(t) }; eat(t); event("clause after"); r }
}
fn f[al: Alloc]() -> Int { with h = H[al](0) { h.park(1); h.park(2); event("body"); return 7 } }
fn main[al: Alloc]() -> Int { f[al]() +% 1 }
