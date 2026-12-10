// corpus.md §5.X.4 R-framealloc-cancel-glue-reenters ❌ R-FrameAlloc
// The cleanup that re-enters is drop glue: `H`'s clause cancels the body's `c.park()` outside its tail position, the guard's `destroy[c] x` runs `Conn`'s glue, and the glue's shielded `c.park()` (no A edge, decision 633) runs `park`'s clause again above the cancelling clause's frame. `H` names no `Alloc` for that frame (R-FrameAlloc clause 8). Static only.
//~ ERROR R-FrameAlloc @9
effect P { once op park() -> Unit; }
handler H(mut first: Bool) for P shared {
    once park() cont k { if self.first { self.first = false; cancel k; event("cancelled") } else { event("park"); resume k(()) } }
}
struct Conn: destruct {} drop[c: P] { shield { c.park() }; event("closed") }
fn main() -> Unit { with c = H(true) { let x = Conn {}; c.park() on_abort { destroy[c] x }; destroy[c] x } }
