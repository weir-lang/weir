// corpus.md §5.K.34 R-fieldloop-binder-drops ❌ R-Bound: a field binder carries its parameter's `drops` bound, so destroying a field value supplies `t` to drop glue, and `t` may not unwind
// `f` is bounded as `T` is (W-FieldLoop clause 2): `T: drops {t}`, so `destroy x` of `x: f` supplies `t` to drop glue, which needs `t.throw: terminal` (R-DropRow); `Catch`'s `raise` does not supply it (R-Bound). Static only (`x` is an `Int`). (kills `src/check/reflect.rs:951:17: delete field drops from struct TypeBoundDecl expression in Checker<'p>::check_field_loop`: `f` would need no capability)
//~ ERROR R-Bound @16
effect Make<Self_> { tail op make(n: Int) -> Self_; }
handler MakeInt for Make<Int> { tail make(n: Int) { n } }
canon Make<Int> = MakeInt;
struct N: forget copy { a: Int }
fn each<T: destruct drops {t} reflect struct(Make)>[t: Throw]() -> Unit {
    comptime for f in fields<T>() {
        let x = with h = canon Make<f> { h.make(1) };
        destroy x;
    }
}
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    with t = Catch { each<N>[t]() };
    0
}
