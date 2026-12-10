// corpus.md §5.W.18 R-dyn-suspend-no-alloc ❌ R-FrameAlloc

// A `dyn` call that may suspend, whose type names no `Alloc` for the call's frame (R-Dyn clause 8). Static only.
//~ ERROR R-FrameAlloc @7
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; resume k(()) } }
fn a1[g: Ys](f: &Box[_] dyn fn[g: Ys](Int) -> Unit, n: Int) -> Unit { f[g](n) }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[g: Ys] |x: Int| -> Unit { g.yld(x) };
    with g = Sum(0) { a1[g](&f, 1) };
    destroy f;
    0
}
