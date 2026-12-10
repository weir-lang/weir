// corpus.md §5.K.1 R-glue-closure-reads-moved-field ❌ R-Escape, W-Move a closure in drop glue reading a field the glue moved, on a later line than the literal

// As R-closure-moved-self-field, over several lines: the closure's body uses `self.inner` as code there uses a moved local, so W-Move is at the use, where the literal's own test put it at the literal (decision 821). Object-liveness monitor.
//~ ERROR W-Move @11
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct Inner: forget { n: Int }
struct Outer: destruct { inner: Inner } drop {
    let i = self.inner;
    let f = || -> Int {
        self.inner.n
    };
    let n = f();
    forget i;
    event("outer")
}
fn main() -> Unit { let o = Outer { inner: Inner { n: 1 } }; destroy o }
