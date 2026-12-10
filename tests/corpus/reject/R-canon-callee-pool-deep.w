// corpus.md §5.W.17 R-canon-callee-pool-deep ❌ R-DropRow: R-canon-callee-pool-narrow two callees deep, `g2n` handing its `U` on to `gn` (decision 7304)
// What `g2n` destroys is its `drops {l}` bound's to give, the clause's `Lg` alone, whatever it hands it on to: the trait row met with `{Lg}` holds no `Free` for the `Box` (R-Canon clause 11). Unchecked, `ambient` fires where `gn`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @12
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
fn g2n<U: drops {l}>[l: Lg](x: U) -> Int { gn<U>[l](x) }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { g2n<T>[l](x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr] { hc.poke(new[al] (1)) } } }
