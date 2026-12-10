// corpus.md §5.D.2 A-tracked-release-glue-suspends ✅ A tracked arena's release, in a callee of the `with` body, runs glue that performs a `linear` op of the handler beyond it: each value's glue suspends the releasing frame and is resumed there, in reverse allocation order, a cell registered in the arena included (decision 3590)

// Natively `Q`'s clause resumes in tail position, so it runs in place (decision 11020) and nothing steps; with the continuation held in a queue (tests/native/queued_tracked_release_glue.w) the release loop runs in `release`, which the suspension makes a step function, each glue a direct call from it; before decision 3590 the runtime ran it and the build left the slice (`suspension through pool_drop…`, exit 2).
//~ OUTCOME value 3
//~ TRACE park, d3, park, d2, park, d1
effect W { linear op wait() -> Unit; }
handler Q for W { linear wait() cont k { event("park"); resume k(()) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else if self.v == 2 { event("d2") } else { event("d3") } }
struct H: destruct { c: Rc[home] D }
fn release[w: W](a: Tracked[D, H]) -> Unit { destroy a }
fn main[al: Alloc]() -> Int {
    with q = Q {
        let a = tracked_arena[al]();
        let x = alloc_ref(a, D { v: 1 });
        let y = alloc_ref(a, D { v: 2 });
        let c = with a { rc[a.alloc](D { v: 3 }) };
        let h = alloc_ref(a, H { c: c });
        release[q](a);
        3
    }
}
