// corpus.md §5.L.1 R-loan-if-join ❌ R-Loan

// `let slot = if coin() { &mut self.a } else { &mut self.b }`: either branch borrows `self`, and the joined `slot` is live across `resume`. No monitor.
//~ ERROR R-Loan @10
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](mut a: Int, mut b: Int) for Yield {
    once yield_(v: Int) cont k {
        let slot = if coin() { &mut self.a } else { &mut self.b };
        *slot = v;
        let r = resume k(());
        *slot = 0;
        r
    }
}
fn main[al: Alloc]() -> Unit { with g = Gen[al](0, 0) { g.yield_(1) } }
