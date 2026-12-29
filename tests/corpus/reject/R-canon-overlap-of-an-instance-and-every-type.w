// corpus.md §5.K.208 R-canon-overlap-of-an-instance-and-every-type ❌ R-Canon: `canon Eq<Foo>` and `canon<T> Eq<T>` both serve `Foo`
// Found by breaking the self-hosted check: with a mutant of `unify` (canon.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Canon @9
//~ UNCHECKED outcome
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool;}
struct Foo: forget {}
handler H<T> for Eq<T> { tail eq(__self: &T, o: &T) { true } }
canon Eq<Foo> = H<Foo>;
canon<T> Eq<T> = H<T>;
fn main() -> Int { 0}
