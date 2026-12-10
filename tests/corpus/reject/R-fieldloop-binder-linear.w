// corpus.md §5.K.34 R-fieldloop-binder-linear ❌ R-Linear: a field binder of a `linear` parameter is `linear`, so a value of the field's type has no destructor
// `f` is bounded as `T` is (W-FieldLoop clause 2): `T: linear`, so `destroy x` of `x: f` is R-Linear. Unchecked, `L`'s field `M` is destroyed instead of consumed. (kills `src/check/reflect.rs:950:17: delete field destr from struct TypeBoundDecl expression in Checker<'p>::check_field_loop`: `f` would be `destruct`)
//~ ERROR R-Linear @13
//~ UNCHECKED violation linear
effect Make<Self_: linear> { tail op make(n: Int) -> Self_; }
struct M: linear {}
handler MakeM for Make<M> { tail make(n: Int) { M {} } }
canon Make<M> = MakeM;
struct L: linear { m: M }
fn each<T: linear reflect struct(Make)>() -> Unit {
    comptime for f in fields<T>() {
        let x = with h = canon Make<f> { h.make(1) };
        destroy x;
    }
}
fn main() -> Int {
    each<L>();
    0
}
