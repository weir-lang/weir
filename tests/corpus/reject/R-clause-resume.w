// corpus.md §5.A R-clause-resume ❌ R-Loan

// `slot` borrows `self` across `resume`, which hands the loan to the continuation.
//~ ERROR R-Loan @10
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
fn main[al: Alloc]() -> Unit { with g = Gen[al](0) { g.yield_(1) } }
//| handler Gen for Yield<i32> {                         // recv = excl
//|     once fn yield_(&mut self, v: i32, k: Cont<(), R>) -> R {
//|         let slot = &mut self.buf[0]; *slot = v;
//|         let r = k.resume(());                        // loan handed off while `slot` is live
//|         *slot = 0; r
//|     }
//| }
