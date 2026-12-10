// corpus.md §5.K.79 A-cancel-cleanup-read-before ✅ R-Loan: a clause reads `*p` before `cancel k`, whose cleanup re-enters the handler and runs the clause again above the first
// The borrow is dead at the `cancel`, so the clause run the cleanup's `c.op()` makes ends nothing in use. tests/native.rs pins it for a function's frames coming from its `Alloc` capability (decision 10385). It was R-cancel-cleanup-starts-child's neighbour, with a nursery child starting at the `cancel`; that child is retired with the `Spawn` stack, and a plain handler `Z`'s `with` keeps the body. Value `()`, trace `finally, cancelled`.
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
fn main[al: Alloc]() -> Unit { with io = LocalExecutor { with c = H[io, al](true) { with f = F[c] { c.op() }; () } } }
