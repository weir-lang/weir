// corpus.md §5.K.34 R-fieldloop-binder-glue-owner ❌ R-TypeBound: destroying a value of a field binder destroys part of its owner `T`, whose instance's field glue needs `Fs`, which `eat` has no `drops` bound to supply
// Decision 5412 (W-FieldLoop clause 2): `f`'s drop row is its owner's, so `destroy c` destroys `T` here (R-TypeBound clause 9) and `eat<S>` holds `S` to `T`'s pool, empty. The binder's own name, which no caller instantiates, held nothing: accepted, and unchecked the glue of `D` runs without `Fs` (ambient monitor).
//~ ERROR R-TypeBound @16
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Mk<Self_> { tail op mk() -> Self_; }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
handler MkD for Mk<D> { tail mk() { D { x: 1 } } }
canon Mk<D> = MkD;
struct S: destruct { d: D }
fn eat<T: reflect struct(Mk)>() -> Int {
    comptime for f in fields<T>() { let c = with h = canon Mk<f> { h.mk() }; destroy c; };
    0
}
fn main() -> Int { with fs = FsLog { eat<S>() } }
