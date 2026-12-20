// corpus.md §5.K R-handout-state-lend-mut-field-method ❌ R-HandOut, R-Store: R-handout-state-lend-mut-field-call with the `&mut` reached through a struct, as a surface method on the field (`self.k.slot()`) is: `slot` hands back `&mut c.r` of the caller's `C`, which `g` repoints at its local (R-HandOut clause 8's third condition; review of round r14852)
// `main` reads `c.r` after the `with`; the borrow-liveness monitor fires there. The store through the result is R-Store too where the capability is a parameter: its state stands for what `get` lends (decision 15320).
//~ ERROR R-HandOut @10
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct C: forget copy { r: &Int }
fn slot(c: &mut C) -> &mut &Int { &mut c.r }
effect E { tail op get() -> &mut &Int; }
handler H(k: &mut C) for E { tail get() { slot(self.k) } }
fn g[e: E]() -> Unit { let x = 5; let q = e.get(); *q = &x; () }
fn main() -> Int {
    let z = 1;
    let c = C { r: &z };
    with h = H(&mut c) { g[h]() };
    let y = 9;
    *c.r
}
