// corpus.md §5.W.17 A-canon-callee-pool-narrow-within ✅ R-Canon: R-canon-callee-pool-narrow installed at a struct whose glue needs only the `Lg` the callee's pool holds (decision 7304)
// `G`'s glue takes an `Lg`, which `gn`'s `drops {l}` gives it: the trait row met with `{Lg}` covers `Wr<G>` (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
struct Wr<U>: destruct { u: U }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { gn<T>[l](x) } }
canon<V> Poke<Wr<V>> = HP<Wr<V>>;
fn main[fr: Free]() -> Int {
    with l = LgF { with hc = canon Poke<Wr<G>>[l, fr] { hc.poke(Wr<G> { u: G { n: 1 } }) } }
}
