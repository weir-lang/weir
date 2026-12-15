// corpus.md §5.K R-handout-state-store-mut-of-mut ❌ R-HandOut: A-frozen-state-op-results-mut-of-mut-written with `*q = &mut y` for a block-local `y`: the state's `&mut` field is re-pointed outside handler code (R-HandOut clause 8)
// Borrow-liveness monitor at the later `**p`.
//~ ERROR R-HandOut @12
//~ ERROR R-HandOut @13
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd {
    tail op peek() -> &&mut Int;
    tail op pm() -> &mut &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail pm() { &mut self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        { let y = 3; let q = h.pm(); *q = &mut y; 0 };
        let z = 9;
        let p = h.peek();
        **p
    }
}
