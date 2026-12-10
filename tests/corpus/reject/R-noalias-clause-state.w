// corpus.md §5.S.6 R-noalias-clause-state ❌ R-Loan: a `tail` clause's `&mut` parameter beside its instance's state holding a copy of it, written through both during the clause (decision 7970)
// `s.set(r)` hands on `r` together with `s`, whose state `q` holds `r`'s copy `r2` (R-Loan *Handing*). A clause holding no continuation marks its parameter `noalias` as a function does (core.md §1.3): unchecked, `x` is written, then `*self.q` writes `n` by the state's route during the clause's activation: `noalias`.
//~ ERROR R-Loan @17
//~ UNCHECKED violation noalias
effect S { tail op set(x: &mut Int) -> Int; }
handler HS(mut q: &mut Int) for S {
    tail set(x: &mut Int) {
        *x = 1;
        *self.q = 2;
        *x
    }
}
fn main() -> Int {
    let n = 0;
    let r = &mut n;
    let r2 = r;
    with s = HS(r2) { s.set(r) }
}
