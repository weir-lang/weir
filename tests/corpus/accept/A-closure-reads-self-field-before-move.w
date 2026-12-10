// corpus.md §5.K.1 A-closure-reads-self-field-before-move ✅ R-closure-moved-self-field's neighbour

// The closure reading `self.inner.n` is called before drop glue moves `self.inner`. Trace `outer`.
//~ OUTCOME value ()
//~ TRACE outer
struct Inner: forget { n: Int }
struct Outer: destruct { inner: Inner } drop {
    let f = || -> Unit { let m = self.inner.n; };
    f();
    let i = self.inner;
    event("outer")
}
fn main() -> Unit { let o = Outer { inner: Inner { n: 1 } }; destroy o }
