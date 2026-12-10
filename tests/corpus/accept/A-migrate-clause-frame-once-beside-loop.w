// corpus.md §5.F A-migrate-clause-frame-once-beside-loop ✅ R-migrate-clause-frame-loop's neighbour: the one perform of `s` is outside the `loop` and the closure, which do not name it
// Only the `with`'s own loop runs `Twice`'s clause, so no run nests above it and the exclusive `c` may stay; a `loop` or closure makes a perform repeat only where it names `s` (`walk::suspends_once`; decision 6601).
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
    with c = Count[al](0) {
        with s = Twice[c](0) {
            s.yield_(1);
            let i = 0;
            loop { if i < 2 { i = i +% 1 } else { break } };
            let f = || -> Unit { hop() };
            f();
            f()
        }
    };
    0
}
