// corpus.md §5.K.68 A-with-exit-tail-resume-write-kernel ✅ R-Loan: a `once` clause whose `resume` is its tail runs no code at the `with`'s exit, so the body may write what the field borrows
// The exit of a `with` uses its instance where `finally` runs or a clause runs code after its `resume` or `cancel` (`runs_at_exit`, R-Escape clause 9; decision 746); weir had counted every suspending clause, `KW.check` only `finally`.
//~ OUTCOME value 3
effect E { once op get() -> Int; }
handler H(f: &Int) for E { once get() cont k { resume k(*self.f) } }
fn main() -> Int {
    let x = 1;
    with h = H(&x) { x = 2; 3 }
}
