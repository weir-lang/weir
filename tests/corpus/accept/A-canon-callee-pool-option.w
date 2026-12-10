// corpus.md §5.W.17 A-canon-callee-pool-option ✅ R-Canon: R-canon-callee-pool-option's handler fixed at `Int` (decision 7304)
// An `Option<Int>` needs nothing to destroy, so the trait row met with `g`'s empty pool covers it (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
fn g<U>(x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg }; }
handler HP<T>[l: Lg] for Poke<T> { tail poke(x: T) { g<Option<T>>(Some<T>(x)) } }
canon Poke<Int> = HP<Int>;
fn main() -> Int { with l = LgF { with hc = canon Poke<Int>[l] { hc.poke(1) } } }
