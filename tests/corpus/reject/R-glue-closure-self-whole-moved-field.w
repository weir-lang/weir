// corpus.md §5.K.22 R-glue-closure-self-whole-moved-field ❌ W-Move, R-Escape
// A-glue-closure-field-after-other-moved's neighbour: the closure borrows `self` whole, which includes the moved `self.a`, and reads it through `r` (decision 283). Object-liveness monitor.
//~ ERROR R-Escape @10
//~ ERROR W-Move @10
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct Inner: forget { n: Int }
struct Outer: destruct { a: Inner, b: Inner } drop {
    let i = self.a;
    let f = || -> Unit { let r = &self; if r.a.n == 1 { event("a") } else { () } };
    f();
    event("outer")
}
fn main() -> Unit { let o = Outer { a: Inner { n: 1 }, b: Inner { n: 2 } }; destroy o }
