// corpus.md §5.K.67 R-store-through-maybe-repointed-op-result-call ❌ R-HandOut, R-Escape: R-store-through-maybe-repointed-op-result with the store by a callee, `put(&mut *q, &x)`
// Decision 3893. The callee's write-back lands where `&mut *q` points, `r` or `y`; it took the loan of `y` alone. Inside Kernel W. Borrow-liveness monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Escape @20
//~ UNCHECKED violation borrow-liveness
fn put(d: &mut &Int, v: &Int) -> Unit { *d = v }
effect E { tail op get() -> &mut &Int; }
handler H(mut r: &mut &Int) for E {
    tail get() { &mut *self.r }
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    with h = H(&mut r) {
        let x = 5;
        let w = 7;
        let y = &w;
        let q = h.get();
        if coin() { q = &mut y; } else { () };
        put(&mut *q, &x);
        **q
    };
    *r
}
