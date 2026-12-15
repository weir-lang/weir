// corpus.md §5.K R-handout-state-store-resume ❌ R-HandOut: R-handout-state-store-op-result through a `once` clause's `resume` value, `&mut self.r` handed to the resumed body, which stores `&x` into the state (R-HandOut clause 8)
// The unchecked run reads the dead borrow after the `with` body; the continuation's monitor fires first.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation cont-capture
// --- shared setup ---
effect E { once op get() -> &mut &Int; tail op rd() -> Int; }
handler H(mut r: &Int) for E {
    once get() cont k { resume k(&mut self.r) }
    tail rd() { *self.r }
}
fn main() -> Int {
    let z = 1;
    with h = H(&z) {
        { let x = 5; let q = h.get(); *q = &x; 0 };
        let y = 9;
        h.rd()
    }
}
