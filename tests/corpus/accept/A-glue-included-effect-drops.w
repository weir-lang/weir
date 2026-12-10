// corpus.md §5.K.168 A-glue-included-effect-drops ✅ `kill<T: drops {x}>[x: A]` destroys a `G` whose glue takes `q: P`, with `effect A : P`: the pool `{x}` supplies it, as the destroy's scope would
// Decision 2823. R-DropRow at ab613238: a pool compared its drop row's effect atoms by name (`destroyable_by`), where the glue's resolution reads inclusion; the pool check is now that resolution alone (trace `p`).
//~ OUTCOME value 0
//~ TRACE p
effect P { tail op p() -> Unit; }
effect A : P { tail op a() -> Unit; }
handler HA for A { tail p() { event("p") } tail a() { () } }
struct G: destruct { n: Int } drop[q: P] { q.p() }
fn kill<T: drops {x}>[x: A](t: T) -> Unit { destroy t }
fn main() -> Int {
    with h = HA { kill<G>[h](G { n: 1 }) };
    0
}
