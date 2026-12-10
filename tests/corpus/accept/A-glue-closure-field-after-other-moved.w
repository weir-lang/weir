// corpus.md §5.K.22 A-glue-closure-field-after-other-moved ✅ Drop glue moves `self.a` out, then a closure reads `self.b`: the closure captures the paths it names, not `self` whole (decision 283; trace `b, outer`)
//~ OUTCOME value ()
//~ TRACE b, outer
struct Inner: forget { n: Int }
struct Outer: destruct { a: Inner, b: Inner } drop {
    let i = self.a;
    let f = || -> Unit { if self.b.n == 2 { event("b") } else { () } };
    f();
    event("outer")
}
fn main() -> Unit { let o = Outer { a: Inner { n: 1 }, b: Inner { n: 2 } }; destroy o }
