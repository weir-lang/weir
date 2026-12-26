// corpus.md §5.K.208 R-typebound-a-box-handed-to-a-bound-with-no-drops ❌ R-TypeBound, R-UnusedCap: `gf` takes any `U` whose drop performs nothing, and a `Box` ends by a `Free`; `l` and `fr` of the handler are used or not on their own account
// Found by breaking the self-hosted check: with a mutant of `is_ended` (pool.weir) it told otherwise, and no other case showed it.
//~ ERROR R-UnusedCap @7
//~ ERROR R-TypeBound @9
//~ UNCHECKED outcome
effect Lg {}
fn gf<U: drops {}>[fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Free, Alloc }; }
handler HP<T>[l: Lg, fr: Free, al: Alloc] for Poke<T> { fallible poke(x: T) { gf<Box[_] T>[fr](new[al] (x)) } }
fn main() -> Int { 0 }
