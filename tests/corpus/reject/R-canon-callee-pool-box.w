// corpus.md §5.W.17 R-canon-callee-pool-box ❌ R-DropRow: a generic canonical clause boxes its `T` and hands the box to a callee whose `drops {fr}` pool frees it, `T` fixed at a struct whose glue needs the row's `Lg` (decision 7304)
// `gf`'s pool is the clause's `Free`, enough for the box but not for `G`'s glue inside it: the trait row met with `{Free}` holds no `Lg` (R-Canon clause 11). Unchecked, `ambient` fires where `gf`'s `destroy` runs `G`'s glue with no `Lg`.
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Free, Alloc }; }
handler HP<T>[l: Lg, fr: Free, al: Alloc] for Poke<T> { fallible poke(x: T) { gf<Box[_] T>[fr](new[al] (x)) } }
canon Poke<G> = HP<G>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<G>[l, fr, al] { hc.poke(G { n: 1 }) } } }
