// corpus.md §5.W.17 R-canon-callee-pool-narrow ❌ R-DropRow: R-canon-callee-pool with a callee whose `drops {l}` bound is narrower than the trait row, the declaration resolved at the installation (decision 7304)
// `gn` destroys its `U` with the `Lg` the clause supplies alone, so the trait row met with it is `{Lg}`, where the installation of `canon<V> Poke<Wr<V>>` at a `Box` needs a `Free` (R-Canon clause 11). Unchecked, `ambient` fires where `gn`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @13
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct Wr<U>: destruct { u: U }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { gn<T>[l](x) } }
canon<V> Poke<Wr<V>> = HP<Wr<V>>;
fn main[al: Alloc, fr: Free]() -> Int {
    with l = LgF { with hc = canon Poke<Wr<Box[heap] Int>>[l, fr] { hc.poke(Wr<Box[heap] Int> { u: new[al] (1) }) } }
}
