// corpus.md §5.X.4 R-framealloc-cancel-finally-reenters ❌ R-FrameAlloc
// `H`'s clause cancels `k` outside its tail position, so its frame is live while the body unwinds; `F`'s `finally` runs as cleanup on that unwind and performs `op` again under `shield`, running the clause a second time above the first (R-FrameAlloc clause 8). `H` has no `Alloc` that frame could come from: R-FrameAlloc at the `with`. A-framealloc-cancel-finally-alloc takes one; A-framealloc-cancel-tail cancels in tail position. Static only (native finding F1).
//~ ERROR R-FrameAlloc @13
effect Act { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
handler H[io: Io](mut first: Bool) for Act shared {
    once op() cont k {
        shield { io.readable() };
        if self.first { self.first = false; cancel k; event("cancelled") } else { resume k(()) }
    }
}
handler F[c: Act] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main() -> Unit { with io = LocalExecutor { with c = H[io](true) { with f = F[c] { c.op() }; () } } }
