// corpus.md §5.D.2 A-rc-last-handle-glue-suspends ✅ The last handle of an `Rc` is dropped in a callee of the `with` body and the payload's glue performs a `linear` op of the handler beyond it: the glue suspends that frame and the cell is freed after it resumes; the first handle's drop only decrements (decision 3590)

// Natively `Q`'s clause resumes in tail position, so it runs in place (decision 11020) and nothing steps; with the continuation held in a queue (tests/native/queued_rc_last_handle_glue.w) the last-handle glue is a fallible call from `drop_last`, which the suspension makes a step function; before decision 3590 the build left the slice (`suspension through pool_drop…`, exit 2).
//~ OUTCOME value 1
//~ TRACE one, park, d1
effect W { linear op wait() -> Unit; }
handler Q for W { linear wait() cont k { event("park"); resume k(()) } }
struct D: destruct { v: Int } drop[w: W] { w.wait(); if self.v == 1 { event("d1") } else { event("d2") } }
fn drop_last[w: W, al: Alloc](r: Rc[_] D) -> Unit { destroy r }
fn main[al: Alloc]() -> Int {
    with q = Q {
        let r = rc[al](D { v: 1 });
        let s = rc_clone(&r);
        destroy r;
        event("one");
        drop_last[q, al](s);
        1
    }
}
