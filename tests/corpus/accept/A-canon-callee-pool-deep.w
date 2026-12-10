// corpus.md §5.W.17 A-canon-callee-pool-deep ✅ R-Canon: R-canon-callee-pool-deep's handler fixed at a struct whose glue needs only the `Lg` both callees pass on (decision 7304)
// `G`'s glue takes an `Lg`, which the trait row met with `g2n`'s `{Lg}` holds (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
fn g2n<U: drops {l}>[l: Lg](x: U) -> Int { gn<U>[l](x) }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { g2n<T>[l](x) } }
canon Poke<G> = HP<G>;
fn main[fr: Free]() -> Int { with l = LgF { with hc = canon Poke<G>[l, fr] { hc.poke(G { n: 1 }) } } }
