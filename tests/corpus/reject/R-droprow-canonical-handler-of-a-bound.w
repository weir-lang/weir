// corpus.md §5.K.207 R-droprow-canonical-handler-of-a-bound ❌ R-DropRow: the clause of a canonical handler installs what its parameter's `canon(Eat)` bound names, whose handler ends a value with the row `{Lg}`, and at `Wr<GA>` that end needs an `Alloc`
// Found by `scripts/matrices.py canon` (cp-nest-ga-tpr): the self-hosted check followed the capabilities of a handler to the canonical handlers they name, not the bounds of its parameters.
//~ ERROR R-DropRow @15
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct GA: destruct { n: Int } drop[a: Alloc] { () }
struct Wr<U>: destruct { u: U }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg }; }
handler HE<V>[l: Lg] for Eat<V> { tail eat(x: V) { destroy x; l.lg(1); 0 } }
canon<V> Eat<V> = HE<V>;
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg }; }
handler HP<T: canon(Eat)>[l: Lg] for Poke<T> { tail poke(x: T) { with c = canon Eat<T>[l] { c.eat(x) } } }
canon<V> Poke<Wr<V>> = HP<Wr<V>>;
fn main() -> Int { with l = LgF { with hc = canon Poke<Wr<GA>>[l] { hc.poke(Wr<GA> { u: GA { n: 1 } }) } } }
