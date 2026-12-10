// corpus.md §5.S.6 R-noalias-cap-chain ❌ R-Loan: a capability whose instance holds a copy of an `&mut` is handed beside it to a callee that marks it `noalias`, and writes through the copy during the call (decision 7970)
// `g[s](r)` hands on `r` together with `s`, whose handler `HS` holds `p`, whose `HP` state holds `r`'s copy (R-Loan *Handing*, clause 4: a capability's instance is a value handed on). Unchecked, `g`'s `a` is written, then `s.go()` writes `n` through `HP`'s `q`, a route not based on `a`, during `g`'s activation: `noalias` (core.md §8.24).
//~ ERROR R-Loan @18
//~ UNCHECKED violation noalias
effect P { tail op poke() -> Unit; }
handler HP(mut q: &mut Int) for P { tail poke() { *self.q = 2 } }
effect S { tail op go() -> Unit; }
handler HS[p: P] for S { tail go() { p.poke() } }
fn g[s: S](a: &mut Int) -> Int {
    *a = 1;
    s.go();
    *a
}
fn main() -> Int {
    let n = 0;
    let r = &mut n;
    with p = HP(r) {
        with s = HS[p] { g[s](r) }
    }
}
