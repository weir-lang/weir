// corpus.md §5.S.2 A-frozen-state-op-results-inner-instance-after ✅ value 5: R-frozen-state-op-results-inner-instance's neighbour, `p = h.peek()` taken after the `with` of `g = S(h.get())` ends
// `g`, built on `h.get()`, borrows `h`'s state until its `with` ends (decision 7805), so `h.peek()` inside it is R-Loan; after it, nothing holds `w` and `**p` reads the 5 written through it. Rewritten by decision 7805 from `p` taken inside `g`'s `with` after the last use of `w`.
//~ OUTCOME value 5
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
        with g = S(h.get()) {
            let w = g.get();
            *w = 5
        };
        let p = h.peek();
        **p
    }
}
