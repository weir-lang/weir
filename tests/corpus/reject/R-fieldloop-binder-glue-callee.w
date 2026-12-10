// corpus.md §5.K.34 R-fieldloop-binder-glue-callee ❌ R-TypeBound: R-fieldloop-binder-glue-owner handing the field value to `kill<X>`, which destroys its `X`: the instance `f` is part of `T`, destroyed in `eat`
// Decision 5412 (W-FieldLoop clause 2, R-TypeBound clause 9): a call instantiating a destroyed parameter at a type naming a field binder destroys the binder's owner here. Unchecked, the ambient monitor.
//~ ERROR R-TypeBound @17
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Mk<Self_> { tail op mk() -> Self_; }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
handler MkD for Mk<D> { tail mk() { D { x: 1 } } }
canon Mk<D> = MkD;
struct S: destruct { d: D }
fn kill<X>(x: X) -> Unit { destroy x }
fn eat<T: reflect struct(Mk)>() -> Int {
    comptime for f in fields<T>() { let c = with h = canon Mk<f> { h.mk() }; kill<f>(c); };
    0
}
fn main() -> Int { with fs = FsLog { eat<S>() } }
