// corpus.md §5.K.1 R-drop-borrowed-field-moved ❌ R-Escape

// A borrow of `self.a` taken in drop glue depends on the field, which glue owns like a local (`self_fields`): moving `self.a` out and destroying it ends the borrow, so reading through `r` is R-Escape (decision 260). Object-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner, k: Int } drop {
    let r = &self.a;
    let x = self.a;
    destroy x;
    let n = r.n;
    ()
}
fn main() -> Unit { let o = Pair { a: Inner { n: 1 }, k: 0 }; destroy o }
