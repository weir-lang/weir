// corpus.md §5.S.2 A-frozen-state-op-results-three-fields-read-first ✅ value 1: R-frozen-state-op-results-three-fields's neighbour, `p = h.peekd()` read before `w = h.get()` is taken and written
// The three-`&mut` state's results meet as a two-field state's do, so the order the two-field state admits is admitted here (decision 7383). The unchecked run is quiet.
//~ OUTCOME value 1
struct P3: forget { a: &mut Int, b: &mut Int, c: &mut Int }
effect Rd {
    tail op peekd() -> &Int;
    tail op get() -> &mut Int;
}
handler S(mut m: P3) for Rd {
    tail peekd() { &*self.m.a }
    tail get() { &mut *self.m.a }
}
fn main() -> Int {
    let x = 1;
    let y = 2;
    let z = 3;
    with h = S(P3 { a: &mut x, b: &mut y, c: &mut z }) {
        let p = h.peekd();
        let v = *p;
        let w = h.get();
        *w = 5;
        v
    }
}
