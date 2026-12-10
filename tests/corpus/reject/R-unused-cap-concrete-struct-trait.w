// corpus.md §5.K.203 R-unused-cap-concrete-struct-trait ❌ R-UnusedCap clause 3 × a trait capability whose `Self` is a named struct, no type parameter: `Eq<P>` bounds no type of the signature, so unused it is rejected
// `count`'s `e: Eq<P>` names the struct `P`, not its type parameter `T` (`mentions` matches a named type only when it is one of the signature's type parameters); the body never compares, so `e` is unused.
//~ ERROR R-UnusedCap @8
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct P: forget copy { v: Int }
handler EqP for Eq<P> { tail eq(__self: &P, o: &P) { (*__self).v == (*o).v } }
canon Eq<P> = EqP;
fn count<T>[e: Eq<P>](x: &T) -> Int { 1 }
fn main() -> Int { let x = 4; with e = canon Eq<P> { count<Int>[e](&x) } }
