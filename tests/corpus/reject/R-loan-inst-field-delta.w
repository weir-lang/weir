// corpus.md §5.S.2 R-loan-inst-field-delta ❌ R-Loan: a perform on an instance whose Δ_inst holds `&mut n` ends a shared loan of `n` live across it (hole 6580)
// As R-loan-inst-field-perform, with `h` reached through `G[h]`'s Δ_inst: `g.go()` enters `h` too (R-Loan clause 2), whose clauses write `n` through its state.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
effect Go { tail op go() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { *self.m = *self.m +% 1 } }
handler G[b: Bump] for Go { tail go() { b.bump() } }
fn main() -> Int {
    let n = 0;
    with h = B(&mut n) {
        with g = G[h] {
            let w = &n;
            g.go();
            *w
        }
    }
}
