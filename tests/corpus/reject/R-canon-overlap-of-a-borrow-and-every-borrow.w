// corpus.md §5.W.17 R-canon-overlap-of-a-borrow-and-every-borrow ❌ R-Canon: `canon Eq<&Point>` beside `canon<T> Eq<&T>`, and `canon Eq<&Slice u8>` beside `canon<T> Eq<&Slice T>`

// `Point` and `u8` are sized, so a parameter stands for each and the two declarations of each pair have a common instance; `&Slice T` and `&U` have none (decision 17705). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct Point: forget copy { x: Int }
handler EqRef<T> for Eq<&T> { tail eq(__self: &&T, o: &&T) { true } }
handler EqView<T> for Eq<&Slice T> { tail eq(__self: &&Slice T, o: &&Slice T) { true } }
handler EqPoint for Eq<&Point> { tail eq(__self: &&Point, o: &&Point) { (**__self).x == (**o).x } }
handler EqBytes for Eq<&Slice u8> { tail eq(__self: &&Slice u8, o: &&Slice u8) { true } }
canon<T> Eq<&T> = EqRef<T>;
canon<T> Eq<&Slice T> = EqView<T>;
// --- case ---
//~ ERROR R-Canon @16
//~ ERROR R-Canon @17
canon Eq<&Point> = EqPoint;
canon Eq<&Slice u8> = EqBytes;
fn main() -> Int { 0 }
