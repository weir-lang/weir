// corpus.md §5.W.18 A-dyn-recursive-suspend ✅ R-FrameAlloc: a suspending `dyn` box calling a captured box of its own type recurses through one dispatcher, its frames from the supplied `Alloc` (trace `y, y, y`)

// `g: Ys any` and `a: Alloc {alloc: tail} portable` are bounds the call site's handler is checked against (R-Bound): the body holds both across `g.yld`, which a `dyn` call site cannot check from the body, and the frames are chunks of `a`, whose `alloc` is `tail` (R-FrameAlloc clause 13). Natively `Sum`'s clause resumes in tail position, so it runs in place (decision 11020): the dispatcher and the instance recurse on the machine stack and take no frame of `a`, the root's (core.md §1.3); with the continuation held in a queue (tests/native/queued_dyn_recursive_suspend.w) they form one recursive component of step functions whose frames come from `a`.
//~ OUTCOME value 0
//~ TRACE y, y, y
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); resume k(()) } }
fn wrapper[al: Alloc](inner: Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit) -> Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit {
    dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x); inner[g, a](x +% 1) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let base = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    let f = wrapper[al](wrapper[al](base));
    with g = Sum(0) { f[g, al](1) };
    destroy f;
    0
}
