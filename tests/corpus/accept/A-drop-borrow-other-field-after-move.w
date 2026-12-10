// corpus.md §5.K.1 A-drop-borrow-other-field-after-move ✅ Drop glue moves `self.a` out, then borrows and reads `self.b`, a field still owned (decision 260)
//~ OUTCOME value ()

struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner, b: Inner } drop {
    let x = self.a;
    destroy x;
    let r = &self.b;
    let n = r.n;
    if n == 2 { event("b2") } else { event("bx") }
}
fn main() -> Unit { let o = Pair { a: Inner { n: 1 }, b: Inner { n: 2 } }; destroy o }
