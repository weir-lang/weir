// corpus.md §5.K R-escape-closure-stores-where-its-own-capability-lends ❌ R-Escape: the closure stores `&x` in what an op of its own capability lends, and is called with `h`, whose state leads to `r`
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; let g = fn[d: E] || -> Unit { let q = d.get(); *q = &x; () }; g[h](); 0 }; let y = 9; h.rd() }
}
