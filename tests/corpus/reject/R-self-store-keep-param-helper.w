// corpus.md §5.L.4 R-self-store-keep-param-helper ❌ R-Store: a clause stores its `keep` parameter into what `self.m` points to through a helper
// `keep` lets a clause store `y` through another op parameter, which the perform site sees; `x`, behind the handler's field, outlives the perform, and `y` points into its frame (R-Store clause 6, decision 664). The direct `*self.m = y` is clause 2's. Borrow-liveness monitor.
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
fn setr(slot: &mut &Int, x: &Int) -> Unit { *slot = x }
effect Set { tail op set(y: keep &Int) -> Unit; }
handler H(mut m: &mut &Int) for Set { tail set(y: &Int) { setr(self.m, y) } }
fn main() -> Int {
    let zero = 0;
    let x: &Int = &zero;
    let out = with h = H(&mut x) { { let z = 7; h.set(&z) }; 0 };
    *x
}
//| fn setr(slot: &mut &Int, x: &Int) { *slot = x }
//| effect Set { fn set(y: keep &Int) -> Unit; }
//| handler H(mut m: &mut &Int) for Set { fn set(y: &Int) { setr(self.m, y) } }
//| fn main() -> Int {
//|     let zero = 0;
//|     let x: &Int = &zero;
//|     let out = with H(&mut x) {
//|         { let z = 7; set(&z) };
//|         0
//|     };
//|     *x
//| }
