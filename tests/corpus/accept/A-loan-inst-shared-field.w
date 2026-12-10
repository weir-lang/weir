// corpus.md §5.S.2 A-loan-inst-shared-field ✅ value 6: R-loan-inst-field-perform's neighbour, an instance whose field is `&Int`
// A shared field is no writer (R-Loan clause 17): entering `h` ends no loan of `n`, so `w` stays live across `h.get()` (decision 6580).
//~ OUTCOME value 6
effect Get { tail op get() -> Int; }
handler G(m: &Int) for Get { tail get() { *self.m } }
fn main() -> Int {
    let n = 3;
    with h = G(&n) {
        let w = &n;
        let x = h.get();
        x +% *w
    }
}
