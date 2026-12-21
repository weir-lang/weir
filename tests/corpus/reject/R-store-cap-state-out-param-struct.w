// corpus.md §5.K R-store-cap-state-out-param-struct ❌ R-Escape: out-parameter channel: &mut of a struct holding Option<&mut &Int>
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/e03_out_struct.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct W: forget { s: Option<&mut &Int> }
effect E { tail op fill(o: &mut W) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail fill(o: &mut W) { (*o).s = Some<&mut &Int>(reb(*self.k)); } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let w = W { s: None<&mut &Int>() }; e.fill(&mut w); match w.s { Some(q) => { *q = p; }, None => {} } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; put[h](&x); 0 }; let y = 9; h.rd() }
}
