// corpus.md §5.K R-handout-state-store-op-result ❌ R-HandOut: an op result `&mut self.r` into a `mut` field holding `&Int` lets the perform site store `&x` into the state, which outlives `x` (R-HandOut clause 8)
// The store runs outside handler code, where R-Store clause 6 judges no outer set (backlog L44 item 17, review four of decision 12629). Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
handler H(mut r: &Int) for E {
    tail get() { &mut self.r }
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
