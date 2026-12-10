// corpus.md §5.K.12 R-reentry-clause-forward ❌ R-NoReentry

// `handler Fwd[e: E] for E { tail go(f: fn() -> Unit) { e.go(f) } }`: the perform site `d.go(…)` cannot see the hand-off to `e` (receiver-loan monitor). `Fwd`'s clause hands its op argument to an op of `e` from Δ_inst; the perform site `d.go(…)` cannot see that, so the clause is rejected.
//~ ERROR R-NoReentry @8
//~ UNCHECKED violation receiver-loan
effect E { tail op go(f: fn() -> Unit) -> Unit; }
handler H(tag: Int) for E { tail go(f: fn() -> Unit) { f() } }
handler Fwd[e: E](tag: Int) for E { tail go(f: fn() -> Unit) { e.go(f) } }
fn main() -> Unit { with e = H(0) { with d = Fwd[e](0) { d.go(|| -> Unit { e.go(|| -> Unit { () }) }) } } }
