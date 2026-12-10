// corpus.md §5.S.2 A-frozen-state-op-results-read-first ✅ value 1: R-frozen-state-op-results-written-between's neighbour, the shared result read before the `&mut` result is taken: `p = h.peek()`, `v = **p`, then `w = h.get()` and `*w = 5`
// `p`'s last use is before `w` is taken, so the exclusive loan `w`'s result takes ends a dead loan (decision 7354).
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
        let p = h.peek();
        let v = **p;
        let w = h.get();
        *w = 5;
        v
    }
}
