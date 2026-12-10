// corpus.md §5.W.17 A-canon-callee-pool-box ✅ R-Canon: R-canon-callee-pool-box's handler fixed at a `Box`, which the callee's `Free` reclaims (decision 7304)
// `Box[heap] Int` needs only a `Free` for its region, which the trait row met with `gf`'s `{Free}` holds (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Free, Alloc }; }
handler HP<T>[l: Lg, fr: Free, al: Alloc] for Poke<T> { fallible poke(x: T) { gf<Box[_] T>[fr](new[al] (x)) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr, al] { hc.poke(new[al] (1)) } } }
