// `release_glue_case`'s tracked arena, `Rc` and `Arc`.
// Replaces tests/native.rs `release_glue_that_suspends_runs_from_the_releasing_frame`.
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W {
    linear wait() cont k { event("q"); push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
struct D: destruct { v: Int } drop[w: W] { w.wait(); event("d") }
fn main[al: Alloc]() -> Int { with q = Q(queue()) { let a = tracked_arena[al](); let x = alloc_ref(a, D { v: 1 }); destroy a; 1 } }

//> outcome: value 1
//> trace: q, d
