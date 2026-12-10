// corpus.md §5.M.3 R-noreentry-callback-alias-in-closure ❌ R-NoReentry: a closure calling a let-alias of a callback is handed to an op of `r`, and the caller's closure for that callback re-enters `r`
// Decision 3044 (hole, found by review during the R-Envelope simplification attempt, decision 3040). `let k = g` and a closure calling `k` reach `r.run`, as a literal, let-bound, or through a callee, and `run` calls it inside its clause, so `main`'s closure enters `r` (or `t`, whose Δ_inst holds `r`) while the clause holds the receiver loan. A closure's opaque calls named the local `k`, not the callback it stands for, so the summary dropped the hand-off; the base checker accepted every shape. Now the alias names `g`, and each call in `main` is R-NoReentry. Receiver-loan monitor. A fourth shape, an exclusive user `Spawn` handler's inline child, went with the `Spawn` stack in round r13000.
//~ ERROR R-NoReentry @18
//~ ERROR R-NoReentry @19
//~ ERROR R-NoReentry @20
//~ ERROR R-NoReentry @21
//~ UNCHECKED violation receiver-loan
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler H(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
effect T { tail op t() -> Unit; }
handler TT[r: Run](tag: Int) for T { tail t() { r.run(|| -> Unit { event("t") }) } }
fn literal[r: Run](g: fn() -> Unit) -> Unit { let k = g; r.run(|| -> Unit { k() }) }
fn let_bound[r: Run](g: fn() -> Unit) -> Unit { let k = g; let c = || -> Unit { k() }; r.run(c) }
fn inner[q: Run](f: fn() -> Unit) -> Unit { q.run(f) }
fn callee[r: Run](g: fn() -> Unit) -> Unit { let k = g; inner[r](|| -> Unit { k() }) }
fn main() -> Int {
    with r = H(0) {
        literal[r](|| -> Unit { r.run(|| -> Unit { event("in") }) });
        let_bound[r](|| -> Unit { r.run(|| -> Unit { event("in") }) });
        callee[r](|| -> Unit { r.run(|| -> Unit { event("in") }) });
        with t = TT[r](0) { literal[r](|| -> Unit { t.t() }) }
    };
    0
}
