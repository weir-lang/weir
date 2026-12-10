// corpus.md §5.S.2 A-frozen-state-op-results-after-last-use ✅ value 5: R-frozen-state-op-results-unread's neighbour, the shared result taken after the `&mut` result's last use: `w = h.get()`, `*w = 5`, then `p = h.peek()` and `**p`
// The form R-Loan clause 14 admits: taking `p` ends `w`'s loan, which nothing uses again (decision 7354).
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
        let w = h.get();
        *w = 5;
        let p = h.peek();
        **p
    }
}
