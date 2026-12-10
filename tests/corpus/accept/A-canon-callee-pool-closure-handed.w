// corpus.md §5.W.17 A-canon-callee-pool-closure-handed ✅ R-Canon: R-canon-callee-pool-closure-handed's closure destroys `T` itself (decision 7304)
// The closure's `destroy` runs with the capabilities it captures, the clause's: its pool is the trait row, which covers the `Box` (R-Canon clause 11).
//~ OUTCOME value 0
fn run<U>(c: fn(U) -> Int, x: U) -> Int { c(x) }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { run<T>(|y: T| -> Int { destroy y; 0 }, x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<Box[heap] Int>[fr] { hc.poke(new[al] (1)) } }
