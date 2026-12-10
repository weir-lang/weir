// corpus.md §5.F A-migrate-clause-frame-callback-shared ✅ R-migrate-clause-frame-callback's neighbour over a `shared` allocator, whose token is portable
// The clause frame's `Free` is held in `cb`'s pin and may go to another thread (R-ShareCap; R-Migrate clauses 2 and 7, decision 9331).
handler Sh[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn u[al: Alloc](cb: fn() -> Unit) -> Unit {
    with c = Sh[al] {
        with s = Twice[c](0) { s.yield_(1); s.yield_(2); cb() }
    }
}
fn main[al: Alloc]() -> Int {
    u[al](|| -> Unit { hop() });
    0
}
