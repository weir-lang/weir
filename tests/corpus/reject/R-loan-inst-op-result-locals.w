// corpus.md §5.O.7 R-loan-inst-op-result-locals ❌ R-HandOut, R-Loan

// As R-loan-inst-op-result-direct with locals declared before `h`, so that the state node `states_of` finds is not an incidental node id. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn main() -> Int {
    let a = 2;
    let b = &a;
    with h = H(1) { with w = V[h] { let p = w.peek(); h.bump(); *p +% *b } }
}
