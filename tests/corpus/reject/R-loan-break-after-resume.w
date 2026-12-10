// corpus.md §5.U R-loan-break-after-resume ❌ R-Loan
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan

// `p` borrows `self.buf` before the loop and is written after the loop exits via `break r`; liveness keeps `p` live across `resume k(())` inside the loop (R-Loan).
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](mut buf: Int) for Yield {
    once yield_(v: Int) cont k {
        let p = &mut self.buf;
        let out = loop { let r = resume k(()); break r };
        *p = 0;
        out
    }
}
fn main[al: Alloc]() -> Unit { with g = Gen[al](0) { g.yield_(1); g.yield_(2) } }
