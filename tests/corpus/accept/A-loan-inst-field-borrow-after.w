// corpus.md §5.S.2 A-loan-inst-field-borrow-after ✅ value 1: R-loan-inst-field-perform's neighbour, the shared borrow taken after the instance's last use
// No use of `h` follows `let w = &n`, so nothing writes `n` while `w` is live (decision 6580).
//~ OUTCOME value 1
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int {
    let n = 0;
    with h = B(&mut n) {
        h.bump();
        let w = &n;
        *w
    }
}
