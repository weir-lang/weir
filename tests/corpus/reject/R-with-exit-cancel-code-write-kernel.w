// corpus.md §5.K.68 R-with-exit-cancel-code-write-kernel ❌ R-Loan: `cancel k; *self.f` reads the field after the body it cancels, at the `with`'s exit, where `x` has been written
// The clause's code after a non-tail `cancel` runs at the `with`'s exit (`runs_at_exit`), so the exit uses the instance and its loan of `x` (decision 746); `KW.check` used it only for `finally`. Static only: place loans have no monitor.
//~ ERROR R-Loan @8
effect E { once op park() -> Int; }
handler H(f: &Int) for E { once park() cont k { cancel k; *self.f } }
fn main() -> Int {
    let x = 1;
    with h = H(&x) { x = 2; 3 }
}
