// A three-stage pipeline of `linear` ops whose every clause is tail-resumptive (bench/iter's
// `yield_linear`; core.md §1.3, decision 11020): each perform calls its clause in place, as a
// `tail` clause's perform does, so no function steps.
// Replaces tests/native.rs `tail_resumptive_pipeline_steps_nothing`.
effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }
handler Sum[a: Alloc](mut t: Int) for Push {
    linear yield(x: Int) cont k { let b = new[a] (x); self.t = self.t +% unbox[a](b); resume k(()) }
    tail total() { self.t }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main[a: Alloc]() -> Int { with s = Sum[a](0) { produce[s](6); s.total() } }

//> outcome: value 15
//> trace:
