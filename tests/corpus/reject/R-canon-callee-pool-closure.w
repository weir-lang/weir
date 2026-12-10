// corpus.md §5.W.17 R-canon-callee-pool-closure ❌ R-DropRow: R-canon-callee-pool with the hand-off inside a closure the clause calls by name (decision 7304)
// A closure is not summarised: its body's hand-off of `T` to `g` is the clause's, so its pool meets the trait row as at a direct call (R-Canon clause 11). Unchecked, `ambient` fires where `g`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
fn g<T>(x: T) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { let c = |y: T| -> Int { g<T>(y) }; c(x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
