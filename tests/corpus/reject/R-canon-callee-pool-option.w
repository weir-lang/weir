// corpus.md §5.W.17 R-canon-callee-pool-option ❌ R-DropRow: a generic canonical clause hands an `Option<T>` to a callee that destroys it with an empty pool, `T` fixed at a struct whose glue needs the row's `Lg` (decision 7304)
// Destroying `Option<T>` destroys the `T` it holds, with `g`'s empty pool, so the trait row met with it holds no `Lg` for `G`'s glue (R-Canon clause 11). Unchecked, `ambient` fires where `g`'s `destroy` runs `G`'s glue with no `Lg`.
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
fn g<U>(x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { tail op poke(x: Self_) -> Int row { Lg }; }
handler HP<T>[l: Lg] for Poke<T> { tail poke(x: T) { g<Option<T>>(Some<T>(x)) } }
canon Poke<G> = HP<G>;
fn main() -> Int { with l = LgF { with hc = canon Poke<G>[l] { hc.poke(G { n: 1 }) } } }
