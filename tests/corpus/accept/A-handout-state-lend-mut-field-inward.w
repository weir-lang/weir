// corpus.md §5.K A-handout-state-lend-mut-field-inward ✅ R-handout-state-lend-mut-field-call's handler lends its `&mut` field inward: `peek` hands `reb(self.k)` to the perform site's callback, whose type keeps the borrow inside the clause (R-HandOut clause 8; decision 12679's form)
//~ OUTCOME value 3
// --- shared setup ---
effect E { tail op peek(f: fn(&mut &Int) -> Int) -> Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &Int) for E {
    tail peek(f: fn(&mut &Int) -> Int) { f(reb(self.k)) }
    tail rd() { **self.k }
}
fn g[e: E]() -> Int {
    let a = e.peek(|p: &mut &Int| -> Int { **p +% 1 });
    a +% e.rd()
}
fn main() -> Int { let z = 1; let r = &z; with h = H(&mut r) { g[h]() } }
