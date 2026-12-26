// A three-stage pipeline of `linear` ops whose every clause is tail-resumptive (bench/iter's
// `yield_linear`; core.md §1.3, decision 11020): each perform calls its clause in place, as a
// `tail` clause's perform does, so no function steps.
// Replaces tests/native.rs `tail_resumptive_pipeline_steps_nothing`.
effect Push { linear op yield(x: Int) -> Unit; once op stop() -> Unit; tail op total() -> Int; }
handler Sum(mut t: Int) for Push {
    linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) }
    once stop() cont k { cancel k; self.t }
    tail total() { self.t }
}
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int { with s = Sum(0) { produce[s](6); s.stop(); s.total() } }

//> outcome: value 15
//> trace:
