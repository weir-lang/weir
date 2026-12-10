// corpus.md §5.W.17 A-canon-callee-pool-role ✅ R-Canon: R-canon-callee-pool-role fixed at a struct whose glue needs the `Lg` the callee holds (decision 7366)
// `G`'s glue takes an `Lg`, which `gn`'s `drops {l}` gives it: the trait row met with `{Lg}` covers `G` (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Lk { tail op lk(n: Int) -> Unit; }
handler LkF for Lk shared { tail lk(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Lk }; }
handler HP<T>[l: Lg, k: Lk] for Poke<T> { tail poke(x: T) { gn<T>[l](x) } }
canon Poke<G> = HP<G>;
fn main() -> Int { with l = LgF { with k = LkF { with hc = canon Poke<G>[l, k] { hc.poke(G { n: 1 }) } } } }
