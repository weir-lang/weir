// corpus.md §5.X.4 A-framealloc-cancel-cleanup-counted ✅ R-FrameAlloc clause 8: A-cancel-cleanup-with-body-arena-frames over a counting `Alloc`: the clause the cleanup's `c.op()` runs above the cancelling one takes one chunk, given back at its tail `resume`, and the `with` body inside the clause takes none
// The cleanup `cancel k` runs suspends on `c` and runs `op`'s clause again above the first (clause 8): its frame is a chunk of `H`'s `al`, here `Count`, taken as it runs and given back at its tail `resume` (clause 7), before `F`'s `finally` goes on. Natively that clause and the `with` body form one recursion; the chunk the drive loop takes is the clause's frame and the body sits in its call area, so no other chunk is taken (decision 5740). The `with` was a nursery's with a child taking its own chunk, a vehicle: a plain handler `Z`'s keeps the body. Every path's value is `()`.
//~ OUTCOME value ()
//~ TRACE chunk, f, finally, cancelled
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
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
    with a = Count[al] { with io = LocalExecutor { with c = H[io, a](true) { with f = F[c] { c.op() }; () } } }
}
