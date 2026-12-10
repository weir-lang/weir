// The corpus case A-dyn-recursive-suspend-counted with `Sum` holding its continuation in a queue
// (decision 11020): the recursing dispatcher steps, each call's frame a chunk of the counting
// `Alloc` (`chunk` in the trace).
handler Count[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int, mut q: Queue[Unit, linear]) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
fn wrapper[al: Alloc](inner: Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit) -> Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit {
    dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x); inner[g, a](x +% 1) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let base = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    let f = wrapper[al](wrapper[al](base));
    with c = Count[al] { with g = Sum(0, queue()) { f[g, c](1) } };
    destroy f;
    0
}
