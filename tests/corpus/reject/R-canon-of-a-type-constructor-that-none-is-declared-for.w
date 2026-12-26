// corpus.md §5.K.208 R-canon-of-a-type-constructor-that-none-is-declared-for ❌ R-Canon: the declarations are for a `Gen`, an array of 2, a `&` and an `Atomic[Int]`; the last function alone asks one of them
// Found by breaking the self-hosted check: with a mutant of `same_head` (same.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @18
//~ ERROR R-Canon @19
//~ ERROR R-Canon @20
//~ ERROR R-Canon @21
//~ ERROR R-Canon @22
//~ ERROR R-Canon @23
//~ ERROR R-Canon @24
//~ UNCHECKED outcome
effect K<Self_> { tail op k(x: &Self_) -> Int; }
handler One<T> for K<T> { tail k(x: &T) { 1 } }
canon<T> K<Gen[_] T> = One<Gen[_] T>;
canon<T> K<Array[2] T> = One<Array[2] T>;
canon<T> K<&T> = One<&T>;
canon K<Atomic[Int]> = One<Atomic[Int]>;
fn ask<T: canon(K)>(x: &T) -> Int { with h = canon K<T> { h.k(x) } }
fn a(x: &Ref[heap] Int) -> Int { ask<Ref[heap] Int>(x) }
fn c(x: &Array[3] Int) -> Int { ask<Array[3] Int>(x) }
fn d(x: & &mut Int) -> Int { ask<&mut Int>(x) }
fn e(x: &Atomic[u8]) -> Int { ask<Atomic[u8]>(x) }
fn f(x: &Mutex[Int]) -> Int { ask<Mutex[Int]>(x) }
fn g(x: &Ptr[heap] Int) -> Int { ask<Ptr[heap] Int>(x) }
fn h(x: &Rc[heap] Int) -> Int { ask<Rc[heap] Int>(x) }
fn i(x: &Array[2] Int) -> Int { ask<Array[2] Int>(x) }
fn main() -> Int { 0 }
