// corpus.md §5.O.7 R-loan-inst-with-value ❌ R-HandOut, R-Loan

// `handler V3[h: Rd] for Get { once get() cont k { cancel k; h.peek() } }`: the clause's value is the `with`'s, and it borrows `H`'s state, so `let p = with w = V3[h] { w.get(); &z }; h.bump(); *p` is a loan of `h` (`check_with`). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @15
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Get { once op get() -> Unit; }
handler V3[h: Rd] for Get { once get() cont k { cancel k; h.peek() } }
fn main() -> Int {
    with h = H(1) {
        let z = 5;
        let p = with w = V3[h] { w.get(); &z };
        h.bump();
        *p
    }
}
