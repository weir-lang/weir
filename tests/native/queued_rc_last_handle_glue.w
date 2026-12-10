// The corpus case A-rc-last-handle-glue-suspends with `Q` holding its continuation in a queue
// (decision 11020): the last handle's glue is a fallible call from `drop_last`, which the
// suspension makes a step function (decision 3590).
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W { linear wait() cont k { event("park"); push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else { event("d2") } }
fn drop_last[w: W, al: Alloc](r: Rc[_] D) -> Unit { destroy r }
fn main[al: Alloc]() -> Int {
    with q = Q(queue()) {
        let r = rc[al](D { v: 1 });
        let s = rc_clone(&r);
        destroy r;
        event("one");
        drop_last[q, al](s);
        1
    }
}
