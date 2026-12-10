// corpus.md §5.W.17 R-canon-callee-pool-glue ❌ R-DropRow: a generic canonical clause destroys a struct holding its `T`, whose drop glue hands the field to a callee with an empty pool (decision 7304)
// `Hg`'s glue destroys its `U` through `g`, with nothing; destroying `Hg<T>` hands the clause's `T` to that glue, whose pool meets the trait row (R-Canon clause 11, R-TypeBound clause 7). Unchecked, `ambient` fires where `g`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
fn g<U>(x: U) -> Int { destroy x; 0 }
struct Hg<U>: destruct { u: U } drop { let u = self.u; let z = g<U>(u); () }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { let h = Hg<T> { u: x }; destroy h; 0 } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
