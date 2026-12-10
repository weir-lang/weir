// corpus.md §5.K.43 R-walk-memo-declared-field-enum ❌ R-TypeBound, R-Kinds, R-Linear, R-DropRow: R-walk-memo-declared-field with the way back to `D<L>` through an enum's payload, and destroyed
// `X<T>` holds `G<L>` through `M<T>`'s `More`. Whether `D`'s `drop` absorbs `y` was asked of `D<L>`, of `D<Int>` and of the generic `D<T>` (whose destroy walks under `T`, so the question was walked below it), and each question's walk was cut where its asking walk was inside; since decision 7327 `D<L>` runs no glue and is linear, so `y` is linear whatever the arguments, decided once by the declarations (the reported set unchanged). `G<L>` and the `Y<T>` of a `linear` `T` are linear; `D<Int>` and `D<T>` run glue that frees storage in `_` (R-DropRow).
//~ ERROR R-Kinds @16
//~ ERROR R-TypeBound @16
//~ ERROR R-Kinds @17
//~ ERROR R-Kinds @18
//~ ERROR R-Linear @19
//~ ERROR R-Kinds @20
//~ ERROR R-Linear @21
//~ ERROR R-TypeBound @21
//~ ERROR R-DropRow @22
//~ ERROR R-DropRow @23
//~ ERROR R-Linear @24
//~ ERROR R-TypeBound @24
struct L: linear { v: Int }
enum M<T>: destruct { Leaf, More(Box[home] G<L>[home]) }
struct X<T>: destruct { y: M<T>[home] }
struct Y<T>: destruct { x: Box[home] X<T>[home], t: T }
struct D<T>: destruct { y: Y<T>[home] } drop {}
struct G<T>: destruct { a: D<T>[home], b: X<T>[home] }
fn k(g: G<L>) -> Int { destroy g; 0 }
fn kd(d: D<Int>) -> Int { destroy d; 0 }
fn kg<T>(d: D<T>) -> Int { destroy d; 0 }
fn ky<T: linear>(y: Y<T>) -> Int { destroy y; 0 }
fn main() -> Int { 1 }
