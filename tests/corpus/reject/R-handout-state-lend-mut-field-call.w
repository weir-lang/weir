// corpus.md §5.K R-handout-state-lend-mut-field-call ❌ R-HandOut, R-Store: a field not declared `mut` whose type reaches an `&mut` is written through by what it is handed: `get` lends `*self.k` through `reb(self.k)`, and `g`, which sees only the capability, stores `&x` there (R-HandOut clause 8's third condition; review of round r14852)
// Without the third condition the field would be exempt as not `mut` and plain through shared borrows, and `rd` would read the dead `x`; the borrow-liveness monitor fires there. The store through the result is R-Store too where the capability is a parameter: its state stands for what `get` lends (decision 15320).
//~ ERROR R-HandOut @10
//~ ERROR R-Store @14
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &Int) for E {
    tail get() { reb(self.k) }
    tail rd() { **self.k }
}
fn g[e: E]() -> Int {
    { let x = 5; let q = e.get(); *q = &x; 0 };
    let y = 9;
    e.rd()
}
fn main() -> Int { let z = 1; let r = &z; with h = H(&mut r) { g[h]() } }
