// corpus.md §5.O.2 A-store-self-moved-arms-field ✅ R-store-self-maybe-moved's neighbour: each arm moves a clause local, and the stored borrow is what the handler's field borrows
// Decision 3651. `self.o` points at `z`, which outlives the `with`. Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
struct S: forget { r: &P }
fn eat(p: P) -> Int { p.x }
effect E { tail op put(c: Bool) -> Unit; tail op get() -> Int; }
handler H(mut s: S, o: &P) for E {
    tail put(c: Bool) {
        let a = P { x: 7 };
        let b = P { x: 9 };
        let m = &mut self.s;
        m.r = if c { eat(a); self.o } else { eat(b); self.o };
    }
    tail get() { self.s.r.x }
}
fn main() -> Int {
    let z = P { x: 1 };
    with h = H(S { r: &z }, &z) { h.put(false); h.get() }
}
