// corpus.md §5.S.2 A-frozen-state-op-results-two-fields-read-first ✅ value 1: R-frozen-state-op-results-two-fields's neighbour, `p = h.peekd()` read before `w = h.get()` is taken and written
// The two-`&mut` state's results meet as a one-field state's do, so the order a one-field state admits is admitted here (decision 7354).
//~ OUTCOME value 1
struct P2: forget { a: &mut Int, b: &mut Int }
effect Rd {
    tail op peekd() -> &Int;
    tail op get() -> &mut Int;
}
handler S(mut m: P2) for Rd {
    tail peekd() { &*self.m.a }
    tail get() { &mut *self.m.a }
}
fn main() -> Int {
    let x = 1;
    let y = 2;
    with h = S(P2 { a: &mut x, b: &mut y }) {
        let p = h.peekd();
        let v = *p;
        let w = h.get();
        *w = 5;
        v
    }
}
