// corpus.md §5.K.168 R-canon-param-field-binder ❌ R-TypeBound: `canon Consume<P<f>>` inside a field loop resolves `canon<U> Consume<P<U>>` at the field binder `f`, which is part of `eat`'s `T`: `DropIt` destroys `T`'s field, whose glue needs `Fs`
// Decision 5412 (R-Canon clause 11, W-FieldLoop clause 2): the declaration's `U` is held where it resolves, here at `f`, whose drop row is its owner's, so the installation destroys `T` (R-TypeBound clause 9) and `eat<S>` holds `S` to `T`'s empty pool. The walk skipped every argument naming a field binder: accepted, and unchecked `D`'s glue runs in the clause without `Fs` (ambient monitor).
//~ ERROR R-TypeBound @23
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
effect Mk<Self_> { tail op mk() -> Self_; }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
handler MkD for Mk<D> { tail mk() { D { x: 1 } } }
canon Mk<D> = MkD;
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
struct S: destruct { d: D }
fn eat<T: reflect struct(Mk)>() -> Int {
    comptime for f in fields<T>() {
        let c = with h = canon Mk<f> { h.mk() };
        with k = canon Consume<P<f>> { k.consume(P<f> { u: c }) };
    };
    0
}
fn main() -> Int { with fs = FsLog { eat<S>() } }
