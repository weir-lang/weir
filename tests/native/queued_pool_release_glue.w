// The corpus case A-pool-release-glue-suspends with `Q` holding its continuation in a queue, so
// its clause suspends rather than run in place (decision 11020): `Holder`'s glue runs the pool's
// release loop itself and steps (decision 3590), each node's glue suspending to `Q`.
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W { linear wait() cont k { event("park"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else if self.v == 2 { event("d2") } else { event("d3") } }
struct Holder: destruct { p: Pool[D] }
fn main[al: Alloc, pn: Panic]() -> Int {
    with q = Q(queue()) {
        let p = pool[al]();
        let g1 = gen_new(p, D { v: 1 });
        let g2 = gen_new(p, D { v: 2 });
        let g3 = gen_new(p, D { v: 3 });
        let d = gen_free[pn](p, g2);
        destroy d;
        let h = Holder { p: p };
        destroy h;
        2
    }
}
