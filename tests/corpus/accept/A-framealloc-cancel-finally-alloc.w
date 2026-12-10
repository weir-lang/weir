// corpus.md §5.X.4 A-framealloc-cancel-finally-alloc ✅ R-FrameAlloc
// R-framealloc-cancel-finally-reenters with `al: Alloc` in `H`'s Δ_inst: the clause frame the cleanup's `op` nests comes from it (R-FrameAlloc clause 8, as clause 6 for a non-tail `resume`).
//~ OUTCOME value ()
//~ TRACE clause, clause, finally, cancelled
effect Act { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
handler H[io: Io, al: Alloc](mut first: Bool) for Act shared {
    once op() cont k {
        shield { io.readable() };
        event("clause");
        if self.first { self.first = false; cancel k; event("cancelled") } else { resume k(()) }
    }
}
handler F[c: Act] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main[al: Alloc]() -> Unit { with io = LocalExecutor { with c = H[io, al](true) { with f = F[c] { c.op() }; () } } }
