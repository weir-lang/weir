// corpus.md §5.K R-handout-state-store-relayed ❌ R-HandOut: R-handout-state-store-op-result performed through `W`, a handler holding `H`'s capability and relaying its op result; `H`'s clause is the one refused, so a relay hands out only what its capability may (R-HandOut clause 8)
// Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
handler H(mut r: &Int) for E {
    tail get() { &mut self.r }
    tail rd() { *self.r }
}
handler W[e: E] for E { tail get() { e.get() } tail rd() { e.rd() } }
fn main() -> Int {
    let z = 1;
    with h = H(&z) {
        with w = W[h] {
            { let x = 5; let q = w.get(); *q = &x; 0 };
            let y = 9;
            w.rd()
        }
    }
}
