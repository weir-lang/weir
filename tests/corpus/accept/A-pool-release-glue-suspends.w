// corpus.md §5.D.2 A-pool-release-glue-suspends ✅ A pool owner held in a struct is released by the struct's glue, and each registered node's glue performs a `linear` op of the handler beyond the `destroy`: the release suspends inside the struct's glue, newest node first; a node freed and destroyed before is not run again (decision 3590)

// Natively `Q`'s clause resumes in tail position, so it runs in place (decision 11020) and nothing steps; with the continuation held in a queue (tests/native/queued_pool_release_glue.w) `Holder`'s glue runs the pool's release loop itself and becomes a step function of the `with` body's `destroy h`; before decision 3590 the build left the slice (exit 2).
//~ OUTCOME value 2
//~ TRACE park, d2, park, d3, park, d1
effect W { linear op wait() -> Unit; }
handler Q for W { linear wait() cont k { event("park"); resume k(()) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else if self.v == 2 { event("d2") } else { event("d3") } }
struct Holder: destruct { p: Pool[D] }
fn main[al: Alloc, pn: Panic]() -> Int {
    with q = Q {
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
