// corpus.md §5.K.68 A-with-exit-delta-perform-tail-resume-kernel ✅ R-Loan: a `once` clause performs on its Δ_inst `L`, not a `Spawn`, then resumes as its tail: no code of it runs at the `with`'s exit
// Only a perform on a Δ_inst `Spawn` leaves a child pending until the clause's block ends (`runs_at_exit`, decision 746); a perform on another capability runs before the `resume`. So the body may write `x`, which the field borrows. Kills `&& -> ||` in `runs_at_exit`'s spawner test (decision 746's mutation pass).
//~ OUTCOME value 3
effect L { tail op log() -> Unit; }
handler Lg for L { tail log() { () } }
effect E { once op get() -> Int; }
handler H[d: L](f: &Int) for E { once get() cont k { d.log(); resume k(*self.f) } }
fn main() -> Int {
    let x = 1;
    with l = Lg { with h = H[l](&x) { x = 2; 3 } }
}
