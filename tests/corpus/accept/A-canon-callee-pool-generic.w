// corpus.md §5.W.17 A-canon-callee-pool-generic ✅ R-Canon: R-canon-callee-pool-generic with a callee whose `drops {fr}` bound takes the clause's `Free` (decision 7304)
// `gf` destroys its `U` with the `Free` the clause supplies, so the trait row met with `{Free}` holds what `f`'s `V: drops {fr}` names, a `Free` serving its region (R-Canon clause 11, R-DropRow clause 14).
//~ OUTCOME value 0
struct Wr<U>: destruct { u: U }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { gf<T>[fr](x) } }
canon<V> Poke<Wr<V>> = HP<Wr<V>>;
fn f<V: drops {fr}>[fr: Free](x: V) -> Int { with hc = canon Poke<Wr<V>>[fr] { hc.poke(Wr<V> { u: x }) } }
fn main[al: Alloc, fr: Free]() -> Int { f<Box[heap] Int>[fr](new[al] (1)) }
