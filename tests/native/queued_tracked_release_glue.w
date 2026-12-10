// The corpus case A-tracked-release-glue-suspends with `Q` holding its continuation in a queue
// (decision 11020): the tracked arena's release loop runs in `release`, which the suspension makes
// a step function (decision 3590).
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W { linear wait() cont k { event("park"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else if self.v == 2 { event("d2") } else { event("d3") } }
struct H: destruct { c: Rc[home] D }
fn release[w: W](a: Tracked[D, H]) -> Unit { destroy a }
fn main[al: Alloc]() -> Int {
    with q = Q(queue()) {
        let a = tracked_arena[al]();
        let x = alloc_ref(a, D { v: 1 });
        let y = alloc_ref(a, D { v: 2 });
        let c = with a { rc[a.alloc](D { v: 3 }) };
        let h = alloc_ref(a, H { c: c });
        release[q](a);
        3
    }
}
