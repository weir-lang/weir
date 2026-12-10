// corpus.md §5.W.17 R-canon-callee-pool-narrow-alloc ❌ R-DropRow: a generic canonical clause hands its `T` to a callee holding the row's `Lg` alone, where the row also has an `Alloc`, and the `canon` declaration fixes `T` at a `Box` (decision 7366)
// An `Alloc` the pool does not hold is not held as its `Free` either (`note_pool`, `held_as_free`): the trait row met with `gn`'s `{l}` is `{Lg}`, with no `Free` for the box (R-Canon clause 11). Unchecked, `ambient` fires where `gn`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Alloc }; }
handler HP<T>[l: Lg, al: Alloc] for Poke<T> { fallible poke(x: T) { gn<T>[l](x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, al] { hc.poke(new[al] (1)) } } }
