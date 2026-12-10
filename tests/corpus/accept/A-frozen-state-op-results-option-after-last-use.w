// corpus.md §5.S.2 A-frozen-state-op-results-option-after-last-use ✅ value 5: R-frozen-state-op-results-option's neighbour, `p = h.peeko()` taken after the last use of `w = h.get()`
// As A-frozen-state-op-results-after-last-use, with the shared result in an `Option` (decision 7354).
//~ OUTCOME value 5
effect Rd {
    tail op peeko() -> Option<&&mut Int>;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peeko() { Some<&&mut Int>(&self.m) }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        *w = 5;
        let p = h.peeko();
        match p {
            Some(q) => **q,
            None => 0,
        }
    }
}
