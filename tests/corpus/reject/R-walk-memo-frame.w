// corpus.md §5.K.43 R-walk-memo-frame ❌ R-TypeBound, R-Linear: a type walk keeps no answer of an instance it is still inside, and keys an instance by its declaration and arguments
// `G<L>` violates `T: destruct`, and its destruction kind is still computed: it is linear through `b: X<L>`, whose walk reaches `Y<L>`'s linear `t` while `X<L>` is in progress (`Y<L>` leads back to `X<L>`, met again as the join's empty answer, decision 7276); an answer of `X<L>` kept from inside that cycle would be partial (decision 620 kept one per frame). `S<L>`'s two fields are distinct pairs, `Q<L>` and `R<L>`: `R<L>` is linear. Each `destroy` is R-Linear.
//~ ERROR R-Linear @12
//~ ERROR R-TypeBound @12
//~ ERROR R-Linear @16
//~ ERROR R-TypeBound @16
struct L: linear { v: Int }
struct X<T>: destruct { y: Box[home] Y<T>[home] }
struct Y<T>: destruct { x: Box[home] X<T>[home], t: T }
struct D<T>: destruct { y: Y<T> } drop { }
struct G<T>: destruct { a: D<T>, b: X<T> }
fn f(g: G<L>) -> Int { destroy g; 0 }
struct Q<T>: destruct { n: Int }
struct R<T>: destruct { t: T }
struct S<T>: destruct { a: Q<T>, b: R<T> }
fn h(s: S<L>) -> Int { destroy s; 0 }
fn main() -> Int { 1 }
