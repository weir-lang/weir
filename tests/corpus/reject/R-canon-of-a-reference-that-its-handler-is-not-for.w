// corpus.md §5.K.208 R-canon-of-a-reference-that-its-handler-is-not-for ❌ R-Canon: `EqInt` answers `Eq<Int>` and is declared canonical for `Eq<&Int>`, another type; the generic impl after it is right
// Found by breaking the self-hosted check: with a mutant of `same_head` (same.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @7
//~ UNCHECKED outcome
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<&Int> = EqInt;
handler DeriveEq<T: reflect> for Eq<T> { tail eq(__self: &T, o: &T) { false } }
struct Pair<A>: forget {}
canon<A> Eq<Pair<A>> = DeriveEq<Pair<A>>;
fn main() -> Int { 0 }
