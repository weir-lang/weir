// corpus.md §5.W.18 A-dyn-suspend ✅ R-FrameAlloc: a `dyn` call that may suspend names an `Alloc` in its type (trace `y, y`)

// The box's type takes `a: Alloc`, from which a suspending call's frame comes where dispatch recurses (R-Dyn clause 8). Natively `Sum`'s clause resumes in tail position, so it runs in place (decision 11020) and no call through the box steps; with the continuation held in a queue (tests/native/queued_dyn_suspend.w) the dispatcher is a direct call the frame pass sizes.
//~ OUTCOME value 0
//~ TRACE y, y
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); resume k(()) } }
fn a1[g: Ys, al: Alloc](f: &Box[_] dyn fn[g: Ys, al: Alloc](Int) -> Unit, n: Int) -> Unit { f[g, al](n); f[g, al](n +% 1) }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[g: Ys, a: Alloc] |x: Int| -> Unit { g.yld(x) };
    with g = Sum(0) { a1[g, al](&f, 1) };
    destroy f;
    0
}
