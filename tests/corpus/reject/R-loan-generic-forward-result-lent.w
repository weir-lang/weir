// corpus.md §5.O.4 R-loan-generic-forward-result-lent ❌ R-HandOut, R-Loan: A-loan-generic-forward-result-unlent's neighbour: the forwarding handler hands out a borrow of its Δ_inst's state, which the generic function's loan of its capability's state may be

// `each<R>` keeps `r = e.forward(x)` live across `j.rec()`, so its summary records the loan of `e`'s state where `j` is entered. Here `R = &Int` and `e = w`, `W[st]` for `Forward<Unit, &Int>`, whose `forward` hands out what `st.get()` answers, `&self.n`: its clauses may lend a Δ_inst's state (R-HandOut clause 5), so the loan may be of `st`'s, and `j = jf`, `JF[st]`, enters `st`, whose `bump` writes `n` while `r` borrows it. Receiver-loan monitor.
//~ ERROR R-HandOut @15
//~ ERROR R-Loan @21
//~ UNCHECKED violation receiver-loan
effect Forward<A: linear, R: linear> { once op forward(args: A) -> R; }
effect J { tail op rec() -> Unit; }
effect S { tail op get() -> &Int; tail op bump() -> Unit; }
fn each<R>[e: Forward<Unit, R>, j: J](x: Unit) -> R {
    let r = e.forward(x);
    j.rec();
    r
}
handler Store(mut n: Int) for S { tail get() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler JF[s: S] for J { tail rec() { s.bump() } }
handler W[e: S] for Forward<Unit, &Int> { tail forward(a: Unit) { e.get() } }
fn main() -> Int {
    with st = Store(1) {
        with jf = JF[st] {
            with w = W[st] { let v = each<&Int>[w, jf](()); *v }
        }
    }
}
