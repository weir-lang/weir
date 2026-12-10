// corpus.md §5.L.1 R-loan-block-tail ❌ R-Loan

// As R-clause-resume, with the borrow of `self` passed through a block tail before it is bound: `let slot = { let q = &mut self.buf; q }`. No monitor.
//~ ERROR R-Loan @10
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](mut buf: Int) for Yield {
    once yield_(v: Int) cont k {
        let slot = { let q = &mut self.buf; q };
        *slot = v;
        let r = resume k(());
        *slot = 0;
        r
    }
}
fn main[al: Alloc]() -> Unit { with g = Gen[al](0) { g.yield_(1) } }
