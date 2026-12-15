// corpus.md §5.S.2 R-frozen-state-op-results-callee ❌ R-HandOut, R-Loan: R-frozen-state-op-results-written-between in a function given the capability, `f[h: Rd]()`: `w = h.get()`, `p = h.peek()`, `*w = 5`, then `**p`
// The capability-parameter route of hole 7354's matrix, refused before the fix too: the handler is unknown in `f`, so each op result may borrow its state and the receiver's entry check orders them. Unchecked: frozen-referent at `**p` before decision 7840; since, receiver-loan fires first, a borrow made through the instance's state used after another of its clauses was entered.
//~ ERROR R-HandOut @12
//~ ERROR R-HandOut @13
//~ ERROR R-Loan @17
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn f[h: Rd]() -> Int {
    let w = h.get();
    let p = h.peek();
    *w = 5;
    **p
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) { f[h]() }
}
