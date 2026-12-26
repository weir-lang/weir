// `release_glue_case`'s pool, outside `NATIVE_SLOW` so the mutation pass runs it: its glue is
// suspending glue by the capability it is handed (`LowerCtx::instantiate_pool_drop`).
// Replaces tests/native.rs `pool_release_glue_that_suspends_runs_from_the_releasing_frame`.
effect W { linear op wait() -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for W {
    linear wait() cont k { event("q"); push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
struct D: destruct { v: Int } drop[w: W] { w.wait(); event("d") }
fn main[al: Alloc]() -> Int { with q = Q(queue()) { let p = pool[al](); let g = gen_new(p, D { v: 1 }); destroy p; 1 } }

//> outcome: value 1
//> trace: q, d
