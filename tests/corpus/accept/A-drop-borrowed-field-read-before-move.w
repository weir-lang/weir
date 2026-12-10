// corpus.md §5.K.1 A-drop-borrowed-field-read-before-move ✅ Drop glue borrows `self.a` and reads through the borrow before it moves the field out and destroys it (decision 260)
//~ OUTCOME value ()

struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner, k: Int } drop {
    let r = &self.a;
    let n = r.n;
    let x = self.a;
    destroy x;
    if n == 1 { event("n1") } else { event("nx") }
}
fn main() -> Unit { let o = Pair { a: Inner { n: 1 }, k: 0 }; destroy o }
