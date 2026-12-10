// corpus.md §5.K.168 A-glue-included-effect-site ✅ `G`'s glue takes `q: P`, and the destroy's scope holds `h: A` with `effect A : P`: `h` is a `P` capability, so the glue performs `p` through `HA`
// Decision 2823. Glue resolution reads effect inclusion (W-Cap clause 7) in the checker, the run time and now native code, whose lookup took only an exact effect (`no `P` capability for drop of `G`` at ab613238): trace `p`.
//~ OUTCOME value 0
//~ TRACE p
effect P { tail op p() -> Unit; }
effect A : P { tail op a() -> Unit; }
handler HA for A { tail p() { event("p") } tail a() { () } }
struct G: destruct { n: Int } drop[q: P] { q.p() }
fn main() -> Int {
    with h = HA { let g = G { n: 1 }; destroy[h] g };
    0
}
