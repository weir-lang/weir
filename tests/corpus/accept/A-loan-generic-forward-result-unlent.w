// corpus.md §5.O.4 A-loan-generic-forward-result-unlent ✅ R-Loan: a generic function's loan of a `Forward<A, R>` capability's state, through a result of type `R`, is of no instance where the forwarding handler supplied hands out an `Int`

// `std::durable`'s shape with no effect-generic handler: `each<R>` keeps `r = e.forward(x)` live across `j.rec()`. Checked once for every `R`, `r` may borrow `e`'s state or a Δ_inst's (R-Loan clause 3), so its summary records the loan of `e` where `j` is entered. The caller supplies `e = w`, `W[st]` for `Forward<Unit, Int>`, whose `forward` hands out the `Int` its Δ_inst `st` answers: by their declarations its clauses lend neither its state nor `st`'s (R-HandOut clause 4), so no loan reaches `st`'s Δ_inst `al`, which `j = jf`, given `al` too, enters (`handed_lent`). It was R-Loan at the call, and at `with Durable::<Shop>` for any activity handler given `Alloc` or `Panic`. Value 7.
//~ OUTCOME value 7
effect Forward<A: linear, R: linear> { once op forward(args: A) -> R; }
effect J { once op rec() -> Unit; }
effect S { once op get() -> Int; }
fn each<R>[e: Forward<Unit, R>, j: J](x: Unit) -> R {
    let r = e.forward(x);
    j.rec();
    r
}
handler Store for S shared { tail get() { 7 } }
handler JF for J shared { tail rec() { () } }
handler W[e: S] for Forward<Unit, Int> shared {
    once forward(a: Unit) cont k {
        let r = e.get() on_abort { cancel k; };
        resume k(r)
    }
}
fn main() -> Int {
    with jf = JF {
        with st = Store {
            with w = W[st] { each<Int>[w, jf](()) }
        }
    }
}
