// corpus.md §5.S.2 R-frozen-state-reborrow-through-state-borrow-direct-write ❌ R-HandOut, R-Loan: R-frozen-state-reborrow-through-state-borrow with `x` written directly rather than through `w = h.get()`
// Unchecked, `s`'s walk passes `h`'s state twice, through `p` and into it at `p`'s place: one instance, so `s` records `h` alone and, no clause of `h` entered since, freezes `x` from its making: frozen-referent at `*s`. With the write through `w`, receiver-loan fires first since decision 7840, so this form keeps `merge`'s one-instance answer observable (decisions 7259, 7843).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &&mut Int; }
handler S(mut m: &mut Int) for Rd { tail peek() { &self.m } }
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let p = h.peek();
        let s = &**p;
        x = 5;
        *s
    }
}
