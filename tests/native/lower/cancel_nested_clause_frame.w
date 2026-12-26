// A clause re-entered under its own `cancel k` (a shielded perform in a `finally` the cancel
// unwinds) nests a clause frame no `Alloc` names: the one named heap frame (R-FrameAlloc *Gap*).
// Replaces tests/native.rs `cancel_nested_clause_frame_differential`.
effect Ask { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
handler H[io: Io](mut first: Bool) for Ask shared {
    once op() cont k {
        shield { io.readable() };
        event("clause");
        if self.first { self.first = false; cancel k } else { resume k(()) }
    }
}
handler F[c: Ask] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main() -> Unit {
    with io = LocalExecutor {
        with c = H[io](true) {
            with f = F[c] { c.op() };
            ()
        }
    }
}

//> outcome: value ()
//> trace: clause, clause, finally
