// The corpus case A-dyn-suspend with `Sum` holding its continuation in a queue, so its clause
// suspends rather than run in place (decision 11020): each call through the `dyn` box steps, its
// dispatcher and the literal's instance step functions.
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int, mut q: Queue[Unit, linear]) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; event("y"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
fn a1[g: Ys, al: Alloc](f: &Box[_] dyn fn[g: Ys, al: Alloc](Int) -> Unit, n: Int) -> Unit { f[g, al](n); f[g, al](n +% 1) }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[g: Ys, a: Alloc] |x: Int| -> Unit { g.yld(x) };
    with g = Sum(0, queue()) { a1[g, al](&f, 1) };
    destroy f;
    0
}
