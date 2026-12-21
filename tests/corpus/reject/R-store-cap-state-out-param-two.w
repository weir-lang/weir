// corpus.md §5.K R-store-cap-state-out-param-two ❌ R-Escape: out-parameter channel: second &mut parameter, the first one also borrow-carrying
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/e06_out_two_shown.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct W: forget { s: Option<&mut &Int> }
effect E { tail op fill(a: &mut Option<&Int>, o: &mut Option<&mut &Int>) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail fill(a: &mut Option<&Int>, o: &mut Option<&mut &Int>) { *o = Some<&mut &Int>(reb(*self.k)); } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let a = None<&Int>(); let o = None<&mut &Int>(); e.fill(&mut a, &mut o); match o { Some(q) => { *q = p; }, None => {} } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; put[h](&x); 0 }; let y = 9; h.rd() }
}
