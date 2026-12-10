// corpus.md §5.K.6 A-finally-borrowed-field-read-before-move-kernel ✅ R-Escape

// R-finally-borrowed-field-moved-kernel with `*p` read before `self.e` moves out: the borrow is dead by then. Both arms move the field, so the arms join on the same ownership. Value 4.
//~ OUTCOME value 4
enum Opt: forget { Full(Int), Empty }
effect E { tail op go() -> Unit; }
handler H(e: Opt) for E {
    tail go() { () }
    finally[c] { match &self.e { Full(p) => { let v = *p; let t = self.e; () }, Empty => { let t = self.e; () } } }
}
fn main() -> Int { with h = H(Full(4)) { 4 } }
