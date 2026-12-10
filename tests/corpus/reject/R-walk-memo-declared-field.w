// corpus.md §5.K.43 R-walk-memo-declared-field ❌ R-TypeBound, W-Name, R-Kinds, R-Linear: a field type that leads back to the instance asking whether it is linear whatever the arguments is cut there
// (found by mutation: `WEIR_MUT_SEED=6641`, mutant 642297 of R-walk-memo-frame, `tparam-bound@copy > consume-insert@move > ty@replace-field`; the checker overflowed its stack) `D<L>`'s `drop` absorbs its linear `y: Y<L>` only if `Y<T>` is linear whatever `T` is (R-Kinds clause 5), and `Y<T>` leads through `X<T>` and `G<L>` back to `D<L>`, which asks again. The question was decided inside the instances that ask it: its walk stopped at `G<L>`, so `Y<T>` was not linear there, and `D<L>` and `G<L>` were linear by their argument. Since decision 7327 `D<L>`, whose argument is linear, runs no glue and is linear whatever `y` is, so the question is not circular: `Y<T>` is linear whatever `T` is and `y` is consumed (the reported set unchanged). `G<L>` also violates `T: destruct`. `X`'s `y`, and through it `Y`'s `x` and `G`'s `b`, are linear fields of `destruct` structs (R-Kinds), and `D`'s glue must consume `self.y` (R-Linear). `X`'s field names region `_` (W-Name).
//~ ERROR R-Kinds @14
//~ ERROR R-TypeBound @14
//~ ERROR W-Name @14
//~ ERROR R-Kinds @18
//~ ERROR R-Linear @24
//~ ERROR R-Kinds @28
struct L: linear {
    v: Int,
}

struct X<T>: destruct {
    y: Box[home] G<L>[_],
}

struct Y<T>: destruct {
    x: Box[home] X<T>[home],
    t: T,
}

struct D<T>: destruct {
    y: Y<T>[home],
} drop {}

struct G<T>: destruct {
    a: D<T>[home],
    b: X<T>[home],
}

fn main() -> Int { 1 }
