// corpus.md §5.S.2 A-frozen-state-op-results-closure-read-first ✅ value 1: R-frozen-state-op-results-closure's neighbour, the closure reading `p = h.peek()` before taking and writing `w = h.get()`
// As A-frozen-state-op-results-read-first, in a closure capturing the capability (decision 7354).
//~ OUTCOME value 1
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let c = || -> Int {
            let p = h.peek();
            let v = **p;
            let w = h.get();
            *w = 5;
            v
        };
        c()
    }
}
