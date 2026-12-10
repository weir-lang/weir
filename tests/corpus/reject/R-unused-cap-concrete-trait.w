// corpus.md §5.K.203 R-unused-cap-concrete-trait ❌ R-UnusedCap clause 3 × a trait capability whose `Self` is no type parameter: `Eq<Int>` bounds no type of the signature, so unused it is rejected
// `count` names no type parameter in `e: Eq<Int>`'s argument, so the parameter is no canonical handler's bound (`mentions`); the body never compares, so `e` is unused.
//~ ERROR R-UnusedCap @7
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn count<T>[e: Eq<Int>](x: &T) -> Int { 1 }
fn main() -> Int { let x = 4; with e = canon Eq<Int> { count<Int>[e](&x) } }
