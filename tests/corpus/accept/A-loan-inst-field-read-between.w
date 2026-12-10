// corpus.md §5.S.2 A-loan-inst-field-read-between ✅ value 3: R-loan-inst-field-perform's neighbour, reading `n` directly between performs with no borrow live across one
// Each read of `n` is a use of the place that ends with it, so the performs that write `n` through `h`'s state meet no live shared loan (decision 6580): the first read sees 1, the second 2.
//~ OUTCOME value 3
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int {
    let n = 0;
    let t = 0;
    with h = B(&mut n) {
        h.bump();
        t = n;
        h.bump();
        t +% n
    }
}
