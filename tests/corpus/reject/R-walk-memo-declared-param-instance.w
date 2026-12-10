// corpus.md §5.K.43 R-walk-memo-declared-param-instance ❌ R-Kinds, R-Linear: decision 678's paradox at a linear argument: `S1<L>`, whose glue was checked with `T` at most `destruct`, ran that glue on a linear field it does not consume
// (hole 7327, found by `tests/metamorphic.rs` `hand_instantiation_keeps_accepted_verdict`: this program, with `W`'s fields unboxed from `Option` and `main` building nothing, was A-walk-memo-declared-param-instance, accepted, and its monomorphisation was refused, R-Linear at `S1__M_L`'s and `S3__M_L`'s glue) `S1.f1` and `S3.f1` were each linear whatever the arguments only if their glue did not consume them, through `S2<T>`'s `W<Tracked[T]>` holding `S1<L>` and `S3<L>`, so `decide_consumed` left both undecided and each walk decided them inside the instances asking: the glue's own walk read `S1<L>`'s and `S3<L>`'s `f1` consumed, so `self.f1` not linear and `drop {}` enough, and the walk of `S1<L>` at `destroy s` read its `f1` consumed, so `S1<L>` `destruct`: the glue ran and `f2: L` was destroyed (the monitor). An instance with a linear argument runs no glue (R-Kinds clause 5), so `S1<L>` and `S3<L>` are linear whatever is consumed, nothing is undecided, `f1` is linear whatever the arguments, and each glue must consume it.
//~ ERROR R-Kinds @11
//~ ERROR R-Kinds @12
//~ ERROR R-Linear @10
//~ ERROR R-Linear @13
//~ ERROR R-Linear @20
//~ UNCHECKED violation linear
struct L: linear { v: Int }
struct S1<T: linear>: destruct { f1: Box[home] S2<T>[home] } drop {}
struct W<U: linear>: destruct { f0: Option<Box[home] S1<L>[home]>, g: Option<Box[home] S3<L>[home]>, u: Option<&U> }
struct S2<T: linear>: destruct { w: Box[home] W<Tracked[T]>[home], f2: T }
struct S3<T: linear>: destruct { f1: Box[home] S2<T>[home] } drop {}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let s: S1<L>[a] = with a {
        let w = new[a.alloc] W<Tracked[L]> { f0: None<Box[a] S1<L>[a]>(), g: None<Box[a] S3<L>[a]>(), u: None<&Tracked[L]>() };
        S1<L> { f1: new[a.alloc] S2<L> { w: w, f2: L { v: 1 } } }
    };
    destroy s;
    1
}
