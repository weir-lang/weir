// corpus.md §5.S.2 R-frozen-state-other-instance-entered-direct-write ❌ R-HandOut, R-Loan: R-frozen-state-other-instance-entered with `x` written directly rather than through an op result of `h`
// Unchecked, `p` freezes `x` until `h` enters a clause; `o.bump()` enters `o`, not `h`, so `*p` meets the write: frozen-referent. With the write through `w = h.get()`, receiver-loan fires first since decision 7840, so this form keeps the instance `p` records observable to frozen-referent (decisions 7259, 7843): recording `o` ends `p`'s freeze at `o.bump()`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int {
    let y = 7;
    let x = 1;
    with o = S(&mut y) {
        with h = S(&mut x) {
            let p = h.peek();
            o.bump();
            x = 5;
            *p
        }
    }
}
