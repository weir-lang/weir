// corpus.md §5.W.17 A-canon-callee-pool-int ✅ R-Canon: R-canon-callee-pool's handler fixed at `Int`, which its callee's empty pool destroys (decision 7304)
// Destroying an `Int` needs nothing, so the trait row met with `g`'s empty pool covers it (R-Canon clause 11).
//~ OUTCOME value 0
fn g<T>(x: T) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { g<T>(x) } }
canon Poke<Int> = HP<Int>;
fn main[fr: Free]() -> Int { with hc = canon Poke<Int>[fr] { hc.poke(1) } }
