// corpus.md §5.W.17 A-canon-callee-pool-narrow-alloc ✅ R-Canon: R-canon-callee-pool-narrow-alloc fixed at a struct whose glue needs the `Lg` the callee holds (decision 7366)
// `G`'s glue takes an `Lg`, which `gn`'s `drops {l}` gives it: the trait row met with `{Lg}` covers `G` (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Alloc }; }
handler HP<T>[l: Lg, al: Alloc] for Poke<T> { fallible poke(x: T) { gn<T>[l](x) } }
canon Poke<G> = HP<G>;
fn main[al: Alloc]() -> Int { with l = LgF { with hc = canon Poke<G>[l, al] { hc.poke(G { n: 1 }) } } }
