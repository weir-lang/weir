// `release_glue_case`'s tracked arena, `Rc` and `Arc`.
// Replaces tests/native.rs `release_glue_that_suspends_runs_from_the_releasing_frame`.
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W {
    linear wait() cont k { event("q"); push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
struct D: destruct { v: Int } drop[w: W] { w.wait(); event("d") }
fn main[al: Alloc]() -> Int { with q = Q(queue()) { let r = arc[al](D { v: 1 }); let s = arc_clone(&r); destroy r; destroy s; 1 } }

//> outcome: value 1
//> trace: q, d
