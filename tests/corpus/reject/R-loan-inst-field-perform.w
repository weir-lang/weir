// corpus.md §5.S.2 R-loan-inst-field-perform ❌ R-Loan: a perform on an instance whose state holds `&mut n` ends a shared loan of `n` live across it (hole 6580)
// `h`'s field holds `&mut n`, so its clauses may write `n` whenever it is entered: the perform `h.bump()` is code run that writes `n` (R-Spawn clause 13), which ends `w`'s shared loan `&n` but the instance's own exclusive one (R-Loan clause 15), and the read `*w` after it is R-Loan. Before decision 6580 only a closure's code ended loans, and unchecked the read sees 1 under a borrow taken at 0 (frozen-referent, decision 6500).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int {
    let n = 0;
    with h = B(&mut n) {
        let w = &n;
        h.bump();
        *w
    }
}
