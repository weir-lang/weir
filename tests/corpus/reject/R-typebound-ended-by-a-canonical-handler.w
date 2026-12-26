// corpus.md §5.K.207 R-typebound-ended-by-a-canonical-handler ❌ R-TypeBound: a function, and a handler, hand a value of their type parameter to the canonical handler of a trait whose row is `{Lg}`, which ends it; at `K` that end needs an `Lk`, which nothing gives it
// Found by `scripts/matrices.py canon` (cp-nestb-lk-plain): the self-hosted check asked only of traits with no row.
//~ ERROR R-TypeBound @12
//~ ERROR R-TypeBound @13
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Lk { tail op lk(n: Int) -> Unit; }
struct K: destruct { n: Int } drop[k: Lk] { k.lk(self.n) }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg }; }
effect Poke<Self_> { tail op poke(x: Self_) -> Int; }
fn main() -> Int { with l = LgF { h<K>[l](K { n: 1 }) +% poked[l]() } }
fn poked[l: Lg]() -> Int { with p = HP<K>[l] { p.poke(K { n: 1 }) } }
fn h<T>[l: Lg](x: T) -> Int { with c = canon Eat<T>[l] { c.eat(x) } }
handler HP<T>[l: Lg] for Poke<T> { tail poke(x: T) { with c = canon Eat<T>[l] { c.eat(x) } } }
handler HE<V>[l: Lg] for Eat<V> { tail eat(x: V) { destroy x; l.lg(1); 0 } }
canon<V> Eat<V> = HE<V>;
