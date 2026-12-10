// The corpus case A-dyn-recursive-suspend with `Sum` holding its continuation in a queue (decision
// 11020): a suspending `dyn` box calling a captured box of its own type recurses through one
// dispatcher, a step function whose frames are root heap frames (R-FrameAlloc clause 5), so the
// run counts them.
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int, mut q: Queue[Unit, linear]) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
fn wrapper[al: Alloc](inner: Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit) -> Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit {
    dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x); inner[g, a](x +% 1) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let base = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    let f = wrapper[al](wrapper[al](base));
    with g = Sum(0, queue()) { f[g, al](1) };
    destroy f;
    0
}
