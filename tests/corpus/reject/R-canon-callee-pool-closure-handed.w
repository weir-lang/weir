// corpus.md §5.W.17 R-canon-callee-pool-closure-handed ❌ R-DropRow: R-canon-callee-pool-closure with the closure handed on to a function that runs it (decision 7304)
// `run` destroys nothing of its `U`; the closure it runs hands `T` to `g`, whose empty pool meets the trait row where the literal is written (R-Canon clause 11). Unchecked, `ambient` fires where `g`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
fn g<T>(x: T) -> Int { destroy x; 0 }
fn run<U>(c: fn(U) -> Int, x: U) -> Int { c(x) }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { run<T>(|y: T| -> Int { g<T>(y) }, x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
