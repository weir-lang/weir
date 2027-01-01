// corpus.md §5.W.17 A-override-copies-where-it-may ✅ R-Override: a function that runs for one bounded `copy`, at a struct that is `copy` where its argument is, asks what the declaration does

// `Pair<A>` is `copy` where `A` is, and the declaration says `A: copy` too (clause 3). `wide` copies what it is answered: two of 3. Value 6.
// --- shared setup ---
effect Id<Self_> { tail op id(__self: &Self_) -> Int row {}; }
fn Id__twin<Self_: canon(Id) copy>(a: &Self_) -> Self_ { *a }
struct Pair<A>: forget copy { a: A, n: Int }
handler Id__Pair<A: copy> for Id<Pair<A>> shared { tail id(__self: &Pair<A>) { __self.n } }
fn Id__Pair__twin<A: copy>(a: &Pair<A>) -> Pair<A> { Pair<A> { a: a.a, n: a.n +% 1 } }
canon<A: copy> Id<Pair<A>> = Id__Pair<A> { Id__twin = Id__Pair__twin };
// --- case ---
//~ OUTCOME value 6
fn wide<T: canon(Id) copy>(x: &T) -> Int { let y = Id__twin<T>(x); let z = y; with h = canon Id<T> { h.id(&y) +% h.id(&z) } }
fn main() -> Int { wide<Pair<u8>>(&Pair<u8> { a: 1u8, n: 2 }) }
