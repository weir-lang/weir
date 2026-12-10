// corpus.md §5.K.168 A-glue-included-effect-instance ✅ `W<G>`'s glue takes `x: A` and destroys its `T`, a `G` whose glue takes `q: P`, with `effect A : P`: the glue instance's pool `{x}` supplies it
// Decision 2823. R-DropRow at ab613238 (a glue instance's arguments are checked as a pool, R-DropRow clause 16, which compared effect names): trace `p`.
//~ OUTCOME value 0
//~ TRACE p
effect P { tail op p() -> Unit; }
effect A : P { tail op a() -> Unit; }
handler HA for A { tail p() { event("p") } tail a() { () } }
struct G: destruct { n: Int } drop[q: P] { q.p() }
struct W<T>: destruct { t: T } drop[x: A] { let t = self.t; destroy t }
fn main() -> Int {
    with h = HA { let w = W<G> { t: G { n: 1 } }; destroy w };
    0
}
