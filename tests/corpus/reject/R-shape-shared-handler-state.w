// corpus.md §5.T R-shape-shared-handler-state ❌ R-ShapeStable, R-SharedState, R-HandOut
//~ ERROR R-HandOut @9
//~ ERROR R-ShapeStable @9
//~ ERROR R-SharedState @9
//~ UNCHECKED violation shape
enum Opt: forget { Full(Int), Empty }
effect E { tail op peek() -> &Int; tail op clear() -> Unit; }
handler H(mut e: Opt, d: Int) for E shared {
    tail peek() { match &self.e { Full(p) => p, Empty => &self.d } }
    tail clear() { self.e = Empty }
}
fn main() -> Int {
    with h = H(Full(7), 0) {
        let p = h.peek();
        h.clear();
        *p
    }
}
