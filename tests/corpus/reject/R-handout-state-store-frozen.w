// corpus.md §5.K R-handout-state-store-frozen ❌ R-HandOut: an op result `&mut self.r` lets a callee store `&n` into the state's struct field, and the perform site then writes `n` while the state still borrows it (R-HandOut clause 8)
// Frozen-referent monitor at `n = 7` (review four of decision 12629, `hs/fld-callee-frozen`).
//~ ERROR R-HandOut @10
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Fld: forget { v: Option<&Int> }
fn store_in(h: &mut Fld, v: &Int) -> Unit { (*h).v = Some<&Int>(v); }
effect E { tail op get_r() -> &mut Fld; tail op rd() -> Int; }
handler H(mut r: Fld) for E {
    tail get_r() { &mut self.r }
    tail rd() { match self.r.v { Some(q) => *q, None => 0 } }
}
fn main() -> Int {
    let z = 1;
    let n = 5;
    with h = H(Fld { v: None<&Int> }) {
        { let v = &n; let q = h.get_r(); store_in(q, v); 0 };
        n = 7;
        h.rd()
    }
}
