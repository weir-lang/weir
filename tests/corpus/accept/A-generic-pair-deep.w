// corpus.md §5.V A-generic-pair-deep ✅ W-TypeArity, R-TypeBound: an instance two fields reach is walked once
// Types 64 levels deep whose declarations reach one type through two fields or payloads: `P<T>`'s two fields of type `T`, `E<T>`'s two payloads, `C<T>`'s `T` and `Q<T>`, `N<T>`'s two `T`s beside a box of itself, and 32 structs that each hold the next twice. A walk of such a type (destruction kind, drop row, portability, regions, …) reaches the same instance once per path, 2^64 here: each walk keeps what it found for each instance it finished below a declaration that branches, and reuses it where the walk is inside the same instances (decision 620). The check is polynomial in the depth. The result is 1.
//~ OUTCOME value 1
struct P<T>: destruct { a: T, b: T }
enum E<T>: destruct { L(T), R(T) }
struct Q<T>: destruct { x: T }
struct C<T>: destruct { a: T, b: Q<T> }
enum M<T>: destruct { Leaf, More(Box[home] N<T>[home]) }
struct N<T>: destruct { a: T, b: T, m: M<T>[home] }
struct A0: destruct { v: Int }
struct A1: destruct { a: A0, b: A0 }
struct A2: destruct { a: A1, b: A1 }
struct A3: destruct { a: A2, b: A2 }
struct A4: destruct { a: A3, b: A3 }
struct A5: destruct { a: A4, b: A4 }
struct A6: destruct { a: A5, b: A5 }
struct A7: destruct { a: A6, b: A6 }
struct A8: destruct { a: A7, b: A7 }
struct A9: destruct { a: A8, b: A8 }
struct A10: destruct { a: A9, b: A9 }
struct A11: destruct { a: A10, b: A10 }
struct A12: destruct { a: A11, b: A11 }
struct A13: destruct { a: A12, b: A12 }
struct A14: destruct { a: A13, b: A13 }
struct A15: destruct { a: A14, b: A14 }
struct A16: destruct { a: A15, b: A15 }
struct A17: destruct { a: A16, b: A16 }
struct A18: destruct { a: A17, b: A17 }
struct A19: destruct { a: A18, b: A18 }
struct A20: destruct { a: A19, b: A19 }
struct A21: destruct { a: A20, b: A20 }
struct A22: destruct { a: A21, b: A21 }
struct A23: destruct { a: A22, b: A22 }
struct A24: destruct { a: A23, b: A23 }
struct A25: destruct { a: A24, b: A24 }
struct A26: destruct { a: A25, b: A25 }
struct A27: destruct { a: A26, b: A26 }
struct A28: destruct { a: A27, b: A27 }
struct A29: destruct { a: A28, b: A28 }
struct A30: destruct { a: A29, b: A29 }
struct A31: destruct { a: A30, b: A30 }
struct A32: destruct { a: A31, b: A31 }
fn pair(x: &P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 1 }
fn either(x: E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<E<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int {
    match x { L(y) => 2, R(y) => 3 }
}
fn cross(x: &C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<C<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 4 }
fn tree(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 5 }
fn diamond(x: &A32) -> Int { 6 }
fn main() -> Int { 1 }
//| struct P<T> { a: T, b: T }   enum E<T> { L(T), R(T) }   struct C<T> { a: T, b: Q<T> }
//| struct N<T> { a: T, b: T, m: M<T> }   enum M<T> { Leaf, More(Box<N<T>> in home) }
//| struct A1 { a: A0, b: A0 } … struct A32 { a: A31, b: A31 }
//| fn pair(x: &P<…64 levels…<Int>…>) -> Int { 1 }   // and `E`, `C`, `N` alike, and `&A32`
