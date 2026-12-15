// corpus.md §5.K A-handout-state-lend-inward ✅ R-handout-state-store-op-result's handler lends its `mut` field inward: `peek` hands `&self.r` to the perform site's callback, whose type keeps the borrow inside the clause (R-HandOut clause 8; decision 12679's form)
//~ OUTCOME value 3
// --- shared setup ---
effect E { tail op peek(f: fn(&&Int) -> Int) -> Int; tail op rd() -> Int; }
handler H(mut r: &Int) for E {
    tail peek(f: fn(&&Int) -> Int) { f(&self.r) }
    tail rd() { *self.r }
}
fn main() -> Int {
    let z = 1;
    with h = H(&z) {
        let a = h.peek(|p: &&Int| -> Int { **p +% 1 });
        a +% h.rd()
    }
}
