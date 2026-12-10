// corpus.md §5.W.29 A-unused-cap-trait-bound ✅ R-UnusedCap clause 3: a trait capability whose `Self` is a type parameter is the type's canonical handler, a bound on `T`, needed by the signature whether or not the body performs on it
// `count` compares nothing yet, but its callers must hand it an `Eq<T>`, as an impl-level `K: Hash` asks. Value 1.
//~ OUTCOME value 1
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn count<T>[e: Eq<T>](x: &T) -> Int { 1 }
fn main() -> Int { let x = 4; with e = canon Eq<Int> { count<Int>[e](&x) } }
//| trait Same {
//|     fn same(&self, o: &Self) -> Bool;
//| }
//| impl Same for Int {
//|     fn same(&self, o: &Int) -> Bool {
//|         *self == *o
//|     }
//| }
//| fn count<T: Same>(x: &T) -> Int {
//|     1
//| }
//| fn main() -> Int {
//|     let x = 4;
//|     count(&x)
//| }
