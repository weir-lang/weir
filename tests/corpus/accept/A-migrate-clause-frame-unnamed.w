// corpus.md §5.F A-migrate-clause-frame-unnamed ✅ R-migrate-clause-frame-backing's neighbour: the body never names `s`, so no clause of `Twice` runs
// With no perform no clause run nests above another, so the `Free` of a nested run's chunk is never held across `hop` and the exclusive `c` may stay (`walk::suspends_once`; decision 6601).
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn main[al: Alloc]() -> Int {
    with c = Count[al](0) { with s = Twice[c](0) { hop() } };
    0
}
