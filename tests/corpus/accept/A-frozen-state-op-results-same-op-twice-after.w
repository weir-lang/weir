// corpus.md §5.S.2 A-frozen-state-op-results-same-op-twice-after ✅ value 5: R-frozen-state-op-results-same-op-twice's neighbour, the second `h.get()` taken after the first result's last use
// The second exclusive result ends the first, which nothing uses again (R-Loan clause 14; decision 7354).
//~ OUTCOME value 5
effect Rd {
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        *w = 5;
        let w1 = h.get();
        let p = &*w1;
        *p
    }
}
