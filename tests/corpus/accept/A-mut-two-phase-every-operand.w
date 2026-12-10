// corpus.md §5.S.7 A-mut-two-phase-every-operand ✅ value 2: a non-receiver `&mut n` operand is two-phase: a later operand's `f(&n)` reads `n` before the call activates it (decision 7941; Rust's two-phase borrows are for autoref receivers only)
// Weir's kept permission: every `&mut` operand of a call is reserved while later operands run (R-Loan clause 16).
//~ OUTCOME value 2
fn f(x: &Int) -> Int { *x }
fn k(a: Int, m: &mut Int, v: Int) -> Int { *m = v +% 1; *m +% a }
fn main() -> Int {
    let n = 1;
    k(0, &mut n, f(&n))
}
