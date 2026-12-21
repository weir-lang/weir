// corpus.md §5.K R-store-cap-state-once-out-param ❌ R-Escape: A `once` op writes its handler's lent `&mut &Int` into an out-parameter, then resumes; `put` stores its argument there.
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/g02_once_resume_out_param.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR R-Escape @13
//~ UNCHECKED violation cont-capture
// --- shared setup ---
effect E { once op fill(o: &mut Option<&mut &Int>) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { once fill(o: &mut Option<&mut &Int>) cont k { *o = Some<&mut &Int>(reb(*self.k)); resume k(()) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let o = None<&mut &Int>(); e.fill(&mut o); match o { Some(q) => { *q = p; }, None => {} } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; put[h](&x); 0 }; let y = 9; h.rd() }
}
