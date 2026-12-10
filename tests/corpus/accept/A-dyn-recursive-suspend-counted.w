// corpus.md §5.W.18 A-dyn-recursive-suspend-counted ✅ R-FrameAlloc clause 12: A-dyn-recursive-suspend over a counting `Alloc`: each suspending `dyn` call takes a frame chunk of the `Alloc` it supplies, in both backends
// Each of the three calls through the boxes (`f`'s, then each wrapper's `inner`) may suspend, so it takes a chunk from `c`, here `Count`, at the call and gives it back when it returns, innermost first. Natively the chunk is taken at every such call either way (decision 5740): `Sum`'s clause runs in place (decision 11020), so the dispatch does not step and leaves the chunk unused; with the continuation held in a queue (tests/native/queued_dyn_recursive_suspend_counted.w) the chunk is the dispatcher's frame.
//~ OUTCOME value 0
//~ TRACE chunk, y, chunk, y, chunk, y, f, f, f
handler Count[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); resume k(()) } }
fn wrapper[al: Alloc](inner: Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit) -> Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit {
    dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x); inner[g, a](x +% 1) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let base = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    let f = wrapper[al](wrapper[al](base));
    with c = Count[al] { with g = Sum(0) { f[g, c](1) } };
    destroy f;
    0
}
