// corpus.md §5.K R-handout-state-lend-mut-field-resume ❌ R-HandOut, R-Store: R-handout-state-lend-mut-field-call through a `once` clause's `resume` value, `reb(self.k)` handed to the resumed body (R-HandOut clause 8's third condition; review of round r14852)
// The continuation's monitor fires when `rd` reads the dead `x`. The store through the result is R-Store too where the capability is a parameter: its state stands for what `get` lends (decision 15320).
//~ ERROR R-HandOut @10
//~ ERROR R-Store @14
//~ UNCHECKED violation cont-capture
// --- shared setup ---
effect E { once op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &Int) for E {
    once get() cont c { resume c(reb(self.k)) }
    tail rd() { **self.k }
}
fn g[e: E]() -> Int {
    { let x = 5; let q = e.get(); *q = &x; 0 };
    let y = 9;
    e.rd()
}
fn main() -> Int { let z = 1; let r = &z; with h = H(&mut r) { g[h]() } }
