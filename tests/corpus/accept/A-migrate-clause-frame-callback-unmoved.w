// corpus.md §5.F A-migrate-clause-frame-callback-unmoved ✅ R-migrate-clause-frame-callback's neighbour whose closure does not move the task
// `cb`'s pin holds the clause frame's `Free`, which may not move, but the closure `main` passes never migrates (R-Migrate clause 7, decision 9331).
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn u[al: Alloc](cb: fn() -> Unit) -> Unit {
    with c = Count[al](0) {
        with s = Twice[c](0) { s.yield_(1); s.yield_(2); cb() }
    }
}
fn main[al: Alloc]() -> Int {
    u[al](|| -> Unit { () });
    0
}
