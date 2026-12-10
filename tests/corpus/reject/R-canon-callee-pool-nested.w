// corpus.md §5.W.17 R-canon-callee-pool-nested ❌ R-DropRow: a generic canonical clause installs another trait at its `T`, resolved through a blanket declaration whose handler destroys it with that trait's narrower row (decision 7304)
// `canon Eat<T>` resolves to `HE<T>`, which destroys `T` with `Eat`'s row, the `Lg` the clause supplies: the trait row of `Poke` met with `{Lg}` holds no `Free` for the `Box` (R-Canon clause 11). Unchecked, `ambient` fires where `HE`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @13
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg }; }
handler HE<V>[l: Lg] for Eat<V> { tail eat(x: V) { destroy x; 0 } }
canon<V> Eat<V> = HE<V>;
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { with c = canon Eat<T>[l] { c.eat(x) } } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr] { hc.poke(new[al] (1)) } } }
