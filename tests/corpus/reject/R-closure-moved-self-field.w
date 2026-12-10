// corpus.md §5.K.1 R-closure-moved-self-field ❌ R-Escape, W-Move

// N01 (decision 283): drop glue moves `self.inner`, then a closure reads `self.inner.n`; a closure's captures did not count `self`'s fields (object-liveness monitor).
//~ ERROR W-Move @10
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct Inner: forget { n: Int }
struct Outer: destruct { inner: Inner } drop {
    let i = self.inner;
    let f = || -> Unit { let m = self.inner.n; };
    f();
    event("outer")
}
fn main() -> Unit { let o = Outer { inner: Inner { n: 1 } }; destroy o }
