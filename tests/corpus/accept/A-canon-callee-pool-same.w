// corpus.md §5.W.17 A-canon-callee-pool-same ✅ R-Canon: R-canon-callee-pool with a callee whose `drops` bound takes the whole trait row (decision 7304)
// `gs` destroys its `U` with every capability the clause has, so the trait row met with its pool is the row, which covers the `Box` (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
fn gs<U: drops {l, fr}>[l: Lg, fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { gs<T>[l, fr](x) } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr] { hc.poke(new[al] (1)) } } }
