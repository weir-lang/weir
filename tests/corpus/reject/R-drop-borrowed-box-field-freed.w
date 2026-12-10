// corpus.md §5.K.1 R-drop-borrowed-box-field-freed ❌ R-Escape

// Drop glue borrows `self.b`, a `Box`, then moves it out and frees it: the borrow depends on the field and is dead (decision 260). Natively the read was a use after free. Object-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct Pair: destruct { b: Box[heap] P } drop[f: Free[heap]] {
    let r = &self.b;
    let x = self.b;
    destroy x;
    let n = r.x;
    if n == 77 { event("same") } else { event("garbage") }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let o = Pair { b: new[al] P { x: 77 } };
    destroy[fr] o;
    0
}
