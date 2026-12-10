// corpus.md §5.W.17 A-canon-callee-pool-nested ✅ R-Canon: R-canon-callee-pool-nested's handler fixed at a struct whose glue needs only the `Lg` the nested installation is given (decision 7304)
// `HE` destroys `G` with the `Lg` the clause supplies `canon Eat<T>`, which the trait row met with `{Lg}` holds (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg }; }
handler HE<V>[l: Lg] for Eat<V> { tail eat(x: V) { destroy x; 0 } }
canon<V> Eat<V> = HE<V>;
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { with c = canon Eat<T>[l] { c.eat(x) } } }
canon Poke<G> = HP<G>;
fn main[fr: Free]() -> Int { with l = LgF { with hc = canon Poke<G>[l, fr] { hc.poke(G { n: 1 }) } } }
