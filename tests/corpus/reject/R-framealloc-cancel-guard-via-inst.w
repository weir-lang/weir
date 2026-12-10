// corpus.md §5.X.4 R-framealloc-cancel-guard-via-inst ❌ R-FrameAlloc
// The guard performs on `Fw`, whose `ping` clause performs `note` on `H` through its Δ_inst: suspending on `Fw` may run `H`'s suspending clauses (`Eff::susp_on` takes the instance's Δ_inst), so the guard re-enters `H` while its clause's `cancel` unwinds the body (R-FrameAlloc clause 8). Static only.
//~ ERROR R-FrameAlloc @11
effect P { once op park() -> Unit; linear op note() -> Unit; }
effect N { linear op ping() -> Unit; }
handler H(mut first: Bool) for P shared {
    once park() cont k { if self.first { self.first = false; cancel k; event("cancelled") } else { resume k(()) } }
    linear note() cont k { event("note"); resume k(()) }
}
handler Fw[c: P] for N shared { linear ping() cont k { c.note(); resume k(()) } }
fn main() -> Unit { with c = H(true) { with n = Fw[c] { c.park() on_abort { n.ping() }; () } } }
