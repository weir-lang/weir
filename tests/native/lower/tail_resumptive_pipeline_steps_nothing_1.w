// A three-stage pipeline of `linear` ops whose every clause is tail-resumptive (bench/iter's
// `yield_linear`; core.md §1.3, decision 11020): each perform calls its clause in place, as a
// `tail` clause's perform does, so no function steps.
// Replaces tests/native.rs `tail_resumptive_pipeline_steps_nothing`.
effect Push { linear op yield(x: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut t: Int) for Push {
    linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) }
    tail total() { self.t }
}
handler Square[down: Push] for Push shared {
    linear yield(x: Int) cont k { down.yield(x *% x); resume k(()) }
    tail total() { down.total() }
}
handler Small[down: Push] for Push shared {
    linear yield(x: Int) cont k { if x < 10 { down.yield(x) } else { () }; resume k(()) }
    tail total() { down.total() }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int {
    with s = Sum(0) { with f = Small[s] { with q = Square[f] { produce[q](6); q.total() } } }
}

//> outcome: value 14
//> trace:
