// corpus.md §5.X.4 A-framealloc-cancel-cleanup-elsewhere ✅ R-FrameAlloc
// `H` cancels outside its tail position with no `Alloc`, and its body suspends on `H` through the `linear` `note` outside cleanup; the guard the cancel runs performs nothing on `H`, so no clause runs above the cancelling one (R-FrameAlloc clause 8 asks only of cleanup, as in `examples/core/stream.w`'s stages).
//~ OUTCOME value ()
//~ TRACE note, guard, cancelled
effect P { once op park() -> Unit; linear op note() -> Unit; }
handler H(mut first: Bool) for P shared {
    once park() cont k { if self.first { self.first = false; cancel k; event("cancelled") } else { resume k(()) } }
    linear note() cont k { event("note"); resume k(()) }
}
fn main() -> Unit { with c = H(true) { c.note(); c.park() on_abort { event("guard") }; () } }
