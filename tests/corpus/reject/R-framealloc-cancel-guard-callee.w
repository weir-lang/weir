// corpus.md §5.X.4 R-framealloc-cancel-guard-callee ❌ R-FrameAlloc
// The cleanup that re-enters is a guard inside a callee: `g`'s summary says its cleanup on an abort suspends on its capability parameter (`cleanup on an abort suspends on c`), which the call instantiates with `H`'s instance. `cancel k` then runs `note`'s clause above the cancelling clause's frame (R-FrameAlloc clause 8). Static only.
//~ ERROR R-FrameAlloc @10
effect P { once op park() -> Unit; linear op note() -> Unit; }
handler H(mut first: Bool) for P shared {
    once park() cont k { if self.first { self.first = false; cancel k; event("cancelled") } else { resume k(()) } }
    linear note() cont k { event("note"); resume k(()) }
}
fn g[c: P]() -> Unit { c.park() on_abort { c.note() } }
fn main() -> Unit { with c = H(true) { g[c](); () } }
