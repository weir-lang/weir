// corpus.md §5.W.17 R-canon-callee-pool-generic ❌ R-DropRow: R-canon-callee-pool's declaration resolved inside a generic function at its own `V: drops {fr}`, called at a `Box` (decision 7304)
// Where `f` installs `canon Poke<Wr<V>>`, its `V` is destroyed with the trait row met with `g`'s empty pool, which holds neither the `fr` `V`'s bound names nor a `Free` for the region `_` (R-Canon clause 11, R-DropRow clause 14): `f` is checked once under its bound, which admits the `Box` `main` gives it. Unchecked, `ambient` fires where `g`'s `destroy` reclaims the box with no `Free`.
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
struct Wr<U>: destruct { u: U }
fn g<U>(x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Free }; }
handler HP<T>[fr: Free] for Poke<T> { tail poke(x: T) { g<T>(x) } }
canon<V> Poke<Wr<V>> = HP<Wr<V>>;
fn f<V: drops {fr}>[fr: Free](x: V) -> Int { with hc = canon Poke<Wr<V>>[fr] { hc.poke(Wr<V> { u: x }) } }
fn main[al: Alloc, fr: Free]() -> Int { f<Box[heap] Int>[fr](new[al] (1)) }
