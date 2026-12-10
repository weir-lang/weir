// corpus.md §5.L.2 R-loan-resume-reenter ❌ R-Loan

// `slot` borrows `self` across `resume`, and the resumed body enters `yield_` again: two clauses hold the state at once (receiver-loan monitor).
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](mut buf: Int) for Yield {
    once yield_(v: Int) cont k {
        let slot = &mut self.buf;
        *slot = v;
        let r = resume k(());
        *slot = 0;
        r
    }
}
fn main[al: Alloc]() -> Unit { with g = Gen[al](0) { g.yield_(1); g.yield_(2) } }
//| once yield_(v: Int) cont k { let slot = &mut self.buf; *slot = v; let r = resume k(()); *slot = 0; r }
//| with g = Gen(0) { g.yield_(1); g.yield_(2) }
