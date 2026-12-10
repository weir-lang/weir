// corpus.md §5.X.4 A-framealloc-cancel-glue-alloc ✅ R-FrameAlloc
// R-framealloc-cancel-glue-reenters with `al: Alloc` in `H`'s Δ_inst: the clause frame the glue's shielded `c.park()` nests above the cancelling clause comes from it (R-FrameAlloc clause 8). The cancelled body's guard destroys `x`, whose glue suspends on `H` and closes before the clause goes on past `cancel k`.
//~ OUTCOME value ()
//~ TRACE park, closed, cancelled
effect P { once op park() -> Unit; }
handler H[al: Alloc](mut first: Bool) for P shared {
    once park() cont k { if self.first { self.first = false; cancel k; event("cancelled") } else { event("park"); resume k(()) } }
}
struct Conn: destruct {} drop[c: P] { shield { c.park() }; event("closed") }
fn main[al: Alloc]() -> Unit { with c = H[al](true) { let x = Conn {}; c.park() on_abort { destroy[c] x }; destroy[c] x } }
