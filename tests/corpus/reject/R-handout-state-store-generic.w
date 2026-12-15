// corpus.md §5.K R-handout-state-store-generic ❌ R-HandOut: a generic handler's `&mut self.v` at `T = &Int`: the state's type is a parameter, so the clause may lend a written field of any type (R-HandOut clause 8)
// Borrow-liveness monitor at `**p`.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect G<T: copy> { tail op get() -> &mut T; }
handler HG<T: copy>(mut v: T) for G<T> { tail get() { &mut self.v } }
fn main() -> Int {
    let z = 1;
    with h = HG<&Int>(&z) {
        { let x = 5; let q = h.get(); *q = &x; 0 };
        let y = 9;
        let p = h.get();
        **p
    }
}
