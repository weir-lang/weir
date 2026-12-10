// corpus.md §5.O.2 A-handout-abort-moved-arms-field ✅ R-handout-abort-maybe-moved's neighbour: each arm moves a clause local, and the `abort` value borrows what the handler's field borrows
// Decision 3650. `self.o` points at `z`, which outlives the `with`. Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn eat(p: P) -> Int { p.x }
effect E { fallible op peek(c: Bool) -> Unit; }
handler H(o: &P) for E {
    fallible peek(c: Bool) {
        let a = P { x: 7 };
        let b = P { x: 9 };
        abort(if c { eat(a); self.o } else { eat(b); self.o })
    }
}
fn main() -> Int {
    let z = P { x: 1 };
    let r = with h = H(&z) { h.peek(false); &z };
    r.x
}
