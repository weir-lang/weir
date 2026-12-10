// corpus.md §5.K.43 R-walk-memo-declared-field-option ❌ R-TypeBound, R-Kinds, R-Linear, R-DropRow: R-walk-memo-declared-field with the way back to `D<L>` through `Option`s and an `Rc`, and destroyed
// `Y<T>` holds `X<T>` inline in an `Option`, and `X<T>` holds `G<L>` through `Option<Rc[home] G<L>>`. The question whether `D`'s `drop` absorbs `y` was cut where its asking walk was inside, as with a `Box`; since decision 7327 `D<L>` runs no glue and is linear, so `y` is linear whatever the arguments, decided once by the declarations (the reported set unchanged). `G<L>` is linear; `D<Int>` runs glue that frees storage in `_` (R-DropRow).
//~ ERROR R-Kinds @12
//~ ERROR R-TypeBound @12
//~ ERROR R-Kinds @13
//~ ERROR R-Linear @14
//~ ERROR R-Kinds @15
//~ ERROR R-Linear @16
//~ ERROR R-TypeBound @16
//~ ERROR R-DropRow @17
struct L: linear { v: Int }
struct X<T>: destruct { y: Option<Rc[home] G<L>[home]> }
struct Y<T>: destruct { x: Option<X<T>[home]>, t: T }
struct D<T>: destruct { y: Y<T>[home] } drop {}
struct G<T>: destruct { a: D<T>[home], b: X<T>[home] }
fn k(g: G<L>) -> Int { destroy g; 0 }
fn kd(d: D<Int>) -> Int { destroy d; 0 }
fn main() -> Int { 1 }
