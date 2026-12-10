// corpus.md §5.K.168 A-canon-param-field-binder ✅ R-Canon, R-TypeBound: R-canon-param-field-binder at a struct whose field's glue needs nothing outside `Consume`'s empty row
// Decision 5412 (R-Canon clause 11): `U = f`, part of `T`, destroys `T` in `eat`, and `S`'s field glue performs nothing `T`'s empty pool lacks. Trace `v`, value 0.
//~ OUTCOME value 0
//~ TRACE v
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
effect Mk<Self_> { tail op mk() -> Self_; }
struct V: destruct { x: Int } drop { event("v") }
handler MkV for Mk<V> { tail mk() { V { x: 1 } } }
canon Mk<V> = MkV;
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
struct S: destruct { v: V }
fn eat<T: reflect struct(Mk)>() -> Int {
    comptime for f in fields<T>() {
        let c = with h = canon Mk<f> { h.mk() };
        with k = canon Consume<P<f>> { k.consume(P<f> { u: c }) };
    };
    0
}
fn main() -> Int { eat<S>() }
