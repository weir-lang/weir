// corpus.md §5.K.34 R-held-canon-callback-loan ❌ R-Held: a task handed to a canonical installation's op calls `step[r, n]`, which suspends on `r`, a handler outside it that is not its executor
// `h.spawn` is checked against the trait bound: `Sp`'s row names `Note`, an installation's capability that may have state, so the bound is exclusive (R-Canon clause 2; its stateless twin A-held-canon-callback-stateless is `shared`, decision 4450). The task suspends on `step`'s own `r`, outside it: R-Held clause 8 (decision 12940). Before that decision its edges reached the perform site, where the clause's exclusive receiver loan made it R-Loan.
//~ ERROR R-Held @12
effect Ex2 { once op run(g: fn() -> Unit) -> Unit; }
effect Note { tail op note() -> Unit; }
effect Sp<Self_> { tail op spawn(__self: &Self_, f: held fn() -> Unit) -> Unit row { Note }; }
handler SpInt[n: Note] for Sp<Int> { tail spawn(__self: &Int, f: fn() -> Unit) { () } }
canon Sp<Int> = SpInt;
fn step[r: Ex2, n: Note](i: Int) -> Unit {
    let x = 1;
    r.run(|| -> Unit { () });
    with h = canon Sp<Int>[n] { h.spawn(&x, || -> Unit { step[r, n](i -% 1) }) }
}
fn main() -> Int { 0 }
