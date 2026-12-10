// corpus.md §5.K.34 A-fieldloop-binder-glue-drops ✅ R-TypeBound: R-fieldloop-binder-glue-owner with `T: drops {fs}` and `Fs` supplied: the field value's glue closes through `fs`
// Decision 5412 (W-FieldLoop clause 2): destroying `c` destroys `T`, which `T`'s `drops` bound supplies; `S`'s field glue needs `Fs`, within it. Trace `close`, value 0.
//~ OUTCOME value 0
//~ TRACE close
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Mk<Self_> { tail op mk() -> Self_; }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
handler MkD for Mk<D> { tail mk() { D { x: 1 } } }
canon Mk<D> = MkD;
struct S: destruct { d: D }
fn eat<T: reflect struct(Mk) drops {fs}>[fs: Fs]() -> Int {
    comptime for f in fields<T>() { let c = with h = canon Mk<f> { h.mk() }; destroy c; };
    0
}
fn main() -> Int { with fs = FsLog { eat<S>[fs]() } }
