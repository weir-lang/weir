// corpus.md §5.X.2 A-framealloc-pool-backing ✅ R-FrameAlloc: a suspending call cycle's frames come from a pool's `alloc`, the pool over an arena, and from one over a user `Alloc` handler over an arena
// `even` and `odd` take their frames from `a` (R-FrameAlloc clause 5): `p.alloc` of a pool backed by `ar`, then `q.alloc` of a pool backed by `Bump` over `ar`. Each frame is a chunk of `Layout { 2048, 16 }` through the pool's `alloc` (R-FrameAlloc clause 13): a node of the pool, whose storage comes from the pool's backing, so the second pool's nodes run `Bump`'s clause, and the trace has its `a`s (decision 5480; before, frames were bumped from the arena behind the pool by static identity and `Bump`'s clause ran for none). Natively the same nodes are taken through the pool's backing pair (`weir_rt_pool_backing`).
//~ OUTCOME value 31
//~ TRACE y, y, y, y, y, y, y, a, a, y, a, y, a, y, a
effect Yield { once op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; event("y"); resume k(()) }
    tail total() { self.n }
}
handler Bump[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("a"); up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    with ar {
        let p = pool[ar.alloc]();
        let r = with p { with s = Sum(0) { even[s, p.alloc](6); s.total() } };
        destroy p;
        let t = with b = Bump[ar.alloc] {
            let q = pool[b]();
            let t = with q { with s = Sum(0) { even[s, q.alloc](4); s.total() } };
            destroy q;
            t
        };
        r +% t
    }
}
