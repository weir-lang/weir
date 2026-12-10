// corpus.md §5.K.113 A-cancel-cleanup-with-body-arena-frames ✅ R-FrameAlloc clause 8: A-cancel-cleanup-read-before with `H`'s `Alloc` an arena's, so the clause and the `with` body inside it take their frames from the arena on the recursion the cleanup's `c.op()` makes
// The cleanup `cancel k` runs suspends on `c` and runs `op`'s clause again above the first, whose `with` body is a step function of the same recursion. Natively that body is the clause's own code and takes its frame from the clause's `Alloc`, the arena behind `a.alloc` (decision 881). The `with` was a nursery's, a vehicle: a plain handler `Z`'s keeps the body. Value `()`, trace `finally, cancelled`.
//~ OUTCOME value ()
//~ TRACE finally, cancelled
enum E: forget copy { Full(Int), Empty }
effect Act { once op op() -> Unit; }
effect T { tail op t() -> Unit; }
effect Q { tail op q() -> Unit; }
handler Z for Q { tail q() { () } }
handler H[io: Io, al: Alloc](mut first: Bool) for Act shared {
    once op() cont k {
        shield { io.readable() };
        if self.first {
            self.first = false;
            let e = Full(1);
            with n = Z {
                n.q();
                let v = match &e { Full(p) => { let x = *p; cancel k; x }, Empty => { cancel k; 0 } };
                event("cancelled")
            }
        } else { resume k(()) }
    }
}
handler F[c: Act] for T { tail t() { () } finally { shield { c.op() }; event("finally") } }
fn main[al: Alloc]() -> Unit {
    let a = arena[al]();
    with a { with io = LocalExecutor { with c = H[io, a.alloc](true) { with f = F[c] { c.op() }; () } } }
}
