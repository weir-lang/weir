// corpus.md §5.X.4 A-framealloc-cancel-tail ✅ R-FrameAlloc
// R-framealloc-cancel-finally-reenters with `cancel k` in tail position (native finding F1 as written): the clause needs no frame past it, so the cancel returns to the delimiter's trampoline as a tail `resume` does and the re-entered clause runs on no live frame of the first (R-FrameAlloc clause 7).
//~ OUTCOME value ()
//~ TRACE clause, clause, finally
effect Act { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
handler H[io: Io](mut first: Bool) for Act shared {
    once op() cont k {
        shield { io.readable() };
        event("clause");
        if self.first { self.first = false; cancel k } else { resume k(()) }
    }
}
handler F[c: Act] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main() -> Unit { with io = LocalExecutor { with c = H[io](true) { with f = F[c] { c.op() }; () } } }
