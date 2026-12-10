// corpus.md §5.W.17 A-canon-callee-pool-alloc-free ✅ R-Canon: a generic canonical clause hands its `T` to a callee whose `drops {al}` holds the row's `Alloc`, and the `canon` declaration fixes `T` at a `Box` (decision 7366)
// A `drops` bound's `Alloc` gives the instance its `Free` (R-TypeBound clause 7), so `ga`'s pool holds the row's `Alloc` as its `Free` (`held_as_free`): the trait row met with it holds that `Free`, which reclaims the box (R-Canon clause 11).
//~ OUTCOME value 0
fn ga<U: drops {al}>[al: Alloc](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Alloc }; }
handler HP<T>[al: Alloc] for Poke<T> { fallible poke(x: T) { ga<T>[al](x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc]() -> Int { with hc = canon Poke<Box[heap] Int>[al] { hc.poke(new[al] (1)) } }
