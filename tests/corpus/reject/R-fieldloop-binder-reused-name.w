// corpus.md §5.K.201 R-fieldloop-binder-reused-name ❌ R-Linear: a field binder ends with its loop, so a later loop's binder of the same name is bounded as its own owner's parameter
// The first loop's `f` ranges over `U`'s fields (`destruct`), the second's over `T`'s (`T: linear`): `destroy x` of `x: f` in the second is R-Linear, as in R-fieldloop-binder-linear. Unchecked, `L`'s field `M` is destroyed instead of consumed. (kills `src/check/mod.rs:404:9: replace ScopeTParams<'p>::pop with ()`: the first binder stayed in scope, and the name index, which keeps a name's first position, resolved the second `f` to it, so `destroy x` was accepted)
//~ ERROR R-Linear @21
//~ UNCHECKED violation linear
effect Make<Self_: linear> { tail op make(n: Int) -> Self_; }
struct M: linear {}
struct D: forget {}
handler MakeM for Make<M> { tail make(n: Int) { M {} } }
handler MakeD for Make<D> { tail make(n: Int) { D {} } }
canon Make<M> = MakeM;
canon Make<D> = MakeD;
struct L: linear { m: M }
struct E: forget { d: D }
fn each<T: linear reflect struct(Make), U: reflect struct(Make)>() -> Unit {
    comptime for f in fields<U>() {
        let y = with h = canon Make<f> { h.make(1) };
        destroy y;
    };
    comptime for f in fields<T>() {
        let x = with h = canon Make<f> { h.make(1) };
        destroy x;
    }
}
fn main() -> Int {
    each<L, E>();
    0
}
