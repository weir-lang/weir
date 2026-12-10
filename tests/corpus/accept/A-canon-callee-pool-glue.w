// corpus.md §5.W.17 A-canon-callee-pool-glue ✅ R-Canon: R-canon-callee-pool-glue with a struct whose glue only performs, its field destroyed where the clause destroys it (decision 7304)
// `Hd`'s glue destroys nothing of its `U`: the field is destroyed after it at the clause's `destroy`, with the trait row, which covers the `Box` (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct Hd<U>: destruct { u: U } drop[l: Lg] { l.lg(1) }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg, Free }; }
handler HP<T>[l: Lg, fr: Free] for Poke<T> { tail poke(x: T) { let h = Hd<T> { u: x }; destroy h; 0 } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc, fr: Free]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, fr] { hc.poke(new[al] (1)) } } }
