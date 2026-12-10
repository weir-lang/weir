// corpus.md §5.K.168 R-canon-param-blanket-field ❌ R-DropRow: R-canon-param-blanket-bounded through a field binder: `canon Consume<f>` resolves through `T`'s `reflect` bound, and `eat<S>` resolves the blanket at the field type `D`, whose glue needs `Fs`
// Decision 5412 (R-Canon clause 5, W-FieldLoop clause 2): a field binder as `Self` resolves through its loop's `reflect` bound, so the installation is not walked in `eat` and the call's R-DropRow is the one report, not an R-TypeBound beside it. Unchecked, the ambient monitor.
//~ ERROR R-DropRow @22
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
effect Mk<Self_> { tail op mk() -> Self_; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
canon<U> Consume<U> = DropIt<U>;
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
handler MkD for Mk<D> { tail mk() { D { x: 1 } } }
canon Mk<D> = MkD;
struct S: destruct { d: D }
fn eat<T: reflect struct(Mk, Consume)>() -> Int {
    comptime for f in fields<T>() {
        let c = with h = canon Mk<f> { h.mk() };
        with k = canon Consume<f> { k.consume(c) };
    };
    0
}
fn main() -> Int { with fs = FsLog { eat<S>() } }
