// corpus.md §5.F A-migrate-clause-frame-shared ✅ R-migrate-clause-frame-backing's neighbour: `Twice`'s clause frames come from a `shared` stateless allocator
// The inner clause returns on another thread and gives its chunk back through `p.free` there, which a portable token may (R-Migrate clause 2; decision 6600).
handler Pass[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc portable](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn main[al: Alloc]() -> Int {
    with p = Pass[al] { with s = Twice[p](0) { s.yield_(1); s.yield_(2); hop() } };
    0
}
