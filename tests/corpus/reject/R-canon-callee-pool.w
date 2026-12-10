// corpus.md §5.W.17 R-canon-callee-pool ❌ R-DropRow: a generic canonical clause hands its `T` to a callee that destroys it with its own, empty pool, and the `canon` declaration fixes `T` at a `Box` (decision 7304)
// R-Canon clause 11 holds an undeclared parameter the clauses destroy to the trait row met with the pool of each destroyer they hand it to: `g`'s undeclared `T` is destroyed with nothing (R-TypeBound clause 9), so `Box[heap] Int`, whose `free` needs the `Free` the row has, is not destroyable there. Unchecked, `ambient` fires where `g`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
fn g<T>(x: T) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { g<T>(x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
