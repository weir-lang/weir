// corpus.md §5.K.208 R-canon-declared-again-for-one-argument-of-its-constructor ❌ R-Canon: each second declaration is for a type that the generic one before it covers; the last is for an array of another length
// Found by breaking the self-hosted check: with a mutant of `same_head` (same.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @13
//~ ERROR R-Canon @15
//~ ERROR R-Canon @17
//~ ERROR R-Canon @19
//~ ERROR R-Canon @21
//~ ERROR R-Canon @23
//~ UNCHECKED outcome
effect K<Self_> { tail op k(x: &Self_) -> Int; }
handler One<T> for K<T> { tail k(x: &T) { 1 } }
canon<T> K<Gen[_] T> = One<Gen[_] T>;
canon K<Gen[_] Int> = One<Gen[_] Int>;
canon<T> K<Ptr[_] T> = One<Ptr[_] T>;
canon K<Ptr[_] Int> = One<Ptr[_] Int>;
canon<T> K<fn(T) -> Int> = One<fn(T) -> Int>;
canon K<fn(Int) -> Int> = One<fn(Int) -> Int>;
canon<T> K<&Slice T> = One<&Slice T>;
canon K<&Slice Int> = One<&Slice Int>;
canon<T> K<Mutex[T]> = One<Mutex[T]>;
canon K<Mutex[Int]> = One<Mutex[Int]>;
canon<T> K<Array[2] T> = One<Array[2] T>;
canon K<Array[2] Int> = One<Array[2] Int>;
canon K<Array[3] Int> = One<Array[3] Int>;
fn main() -> Int { 0 }
