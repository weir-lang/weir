// corpus.md §5.K.34 R-fieldloop-write-inside-field ❌ W-ExplicitDrop, R-Init: `w.inner.[f] = …` writes inside a field of uninitialised `*w`, not one field of the loop's target
// `w.inner` is a field of uninitialised `*w`, so the write is inside it (R-Init clause 3, which no field loop is an exception to), over an old value of abstract type `f` (W-ExplicitDrop), and `*w` is never initialised (R-Init). Unchecked, the interpreter refuses the store. (kills `src/check/init.rs:38:45: replace match guard local(b) == Some(target) || through_out(b) with true in Checker<'_>::init_write_kind`)
//~ ERROR R-Init @14
//~ ERROR W-ExplicitDrop @14
//~ ERROR R-Init @16
//~ UNCHECKED ill-formed
effect Make<Self_> { tail op make(n: Int) -> Self_; }
handler MakeInt for Make<Int> { tail make(n: Int) { n } }
canon Make<Int> = MakeInt;
struct N: forget copy { a: Int, b: Int }
struct Wrap<T>: forget { inner: T }
fn fill<T: reflect struct(Make)>(w: &out Wrap<T>) -> Unit {
    comptime for f in fields<T>() {
        w.inner.[f] = with h = canon Make<f> { h.make(1) };
    }
}
fn main() -> Int {
    let w: Wrap<N> = uninit;
    fill<N>(&mut w);
    w.inner.b
}
