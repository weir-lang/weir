// corpus.md §5.S.6 A-noalias-two-phase-operand ✅ value 5: a call's `&mut` operand reserved while a later operand reads its place, in front of a callee marking it `noalias`, and the same inside one (decision 7970)
// R-Loan clause 16: a call's `&mut` operands are activated at the call, so `f(&n)` reads `n` before `g`'s activation begins; inside `h`, `g(&mut *a, f(&*a))` reads through `a` before `g`'s. Neither read falls inside the activation it precedes: `noalias` stays quiet.
fn f(r: &Int) -> Int { *r }
fn g(m: &mut Int, k: Int) -> Int {
    *m = k +% 1;
    *m
}
fn h(a: &mut Int) -> Int { g(&mut *a, f(&*a)) }
fn main() -> Int {
    let n = 1;
    let x = g(&mut n, f(&n));
    x +% h(&mut n)
}
