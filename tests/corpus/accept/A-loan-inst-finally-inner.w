// corpus.md §5.S.2 A-loan-inst-finally-inner ✅ value 0: R-loan-inst-field-finally's neighbour, `n` read in the body with no borrow live at the `with`'s exit
// The body reads `n` directly, so the `finally` that writes `n` through `self.m` at the exit meets no live loan (decision 6580). R-loan-inst-finally-inner takes `w = &n` in the body instead, which ends the instance's `&mut n` (decision 7191).
//~ OUTCOME value 0
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn main() -> Int {
    let n = 0;
    let v = 0;
    with h = B(&mut n) { v = n; h.bump() };
    v
}
