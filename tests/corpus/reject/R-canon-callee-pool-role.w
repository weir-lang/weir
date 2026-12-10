// corpus.md §5.W.17 R-canon-callee-pool-role ❌ R-DropRow: a generic canonical clause hands its `T` to a callee holding the row's `Lg` alone, where the row also has an `Lk`, and the `canon` declaration fixes `T` at a struct whose glue needs the `Lk` (decision 7366)
// A pool holds a capability by its identity, not by another of the same role (`note_pool`): `gn`'s `{l}` holds no `Lk`, so the trait row met with it is `{Lg}` (R-Canon clause 11). Unchecked, `ambient` fires where `gn`'s `destroy` runs `K`'s glue with no `Lk`.
//~ ERROR R-DropRow @13
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Lk { tail op lk(n: Int) -> Unit; }
handler LkF for Lk shared { tail lk(n: Int) { () } }
struct K: destruct { n: Int } drop[k: Lk] { k.lk(self.n) }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Lk }; }
handler HP<T>[l: Lg, k: Lk] for Poke<T> { tail poke(x: T) { gn<T>[l](x) } }
canon Poke<K> = HP<K>;
fn main() -> Int { with l = LgF { with k = LkF { with hc = canon Poke<K>[l, k] { hc.poke(K { n: 1 }) } } } }
