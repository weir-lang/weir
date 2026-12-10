// corpus.md §5.K.168 A-canon-row-included-effect ✅ a canonical clause destroys its argument, whose glue performs `P`, and the trait row names `A`, which includes `P`: the declaration's pool `{x}` supplies the glue's `q: P` as a call's would
// Was R-canon-row-included-effect (R-DropRow, decision 2700: the declaration's pool check compared effect atoms by name, reading no inclusion). Decision 2823 reads inclusion in every pool, as a destroy site's resolution did, and native glue resolves an included effect. Value 0, trace `p`.
//~ OUTCOME value 0
//~ TRACE p
effect P { tail op p() -> Unit; }
effect A : P { tail op a() -> Unit; }
handler HA for A { tail p() { event("p") } tail a() { () } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { A }; }
handler DropIt<T>[x: A] for Consume<T> { tail consume(v: T) { destroy v } }
struct G: destruct { n: Int } drop[q: P] { q.p() }
canon Consume<G> = DropIt<G>;
fn main() -> Int {
    with h = HA { with c = canon Consume<G>[h] { c.consume(G { n: 1 }) } };
    0
}
