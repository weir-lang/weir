// corpus.md §5.S.2 R-loan-inst-field-call ❌ R-Loan: a call handed a capability whose instance holds `&mut n` ends a shared loan of `n` live across it (hole 6580)
// As R-loan-inst-field-perform, with the perform inside `go`, which `go[h]()` hands `h`: the call enters `h`'s instance (R-Loan clause 1), whose clauses write `n` through its state.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
fn go[b: Bump]() -> Unit { b.bump() }
fn main() -> Int {
    let n = 0;
    with h = B(&mut n) {
        let w = &n;
        go[h]();
        *w
    }
}
