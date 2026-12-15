// corpus.md §5.S.2 R-state-lend-two-clauses-int ❌ R-HandOut, R-Loan: R-state-lend-two-clauses-box with an `Int` behind the state's `&mut`: `peek` lends `&*self.m`, `bump` writes `*self.m`, and the body reads the result after `h.bump()`
// The monitor half of design decision 84 (decision 7840): a borrow made through an instance's state is one of that state, so `*p`, used after `h.bump()` entered another clause of the exclusive instance, is receiver-loan. Before, the run ended `value 2` (decision 7108 (2), spikes/r7100-monitor-handles/unseen/excl-cross-entry.w): frozen-referent's freeze of `x` lapses at the entry, and nothing frees.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let p = h.peek();
        h.bump();
        *p
    }
}
