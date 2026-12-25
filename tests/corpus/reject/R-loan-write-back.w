// corpus.md §5.L.1 R-loan-write-back ❌ R-Loan

// `put(&mut h, &mut self.buf)` stores the borrow of `self` into `h`, which is live across `resume`. No monitor.
//~ ERROR R-Loan @13
struct H: forget { r: &mut Int }
fn put(h: &mut H, x: &mut Int) -> Unit { h.r = x; }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen[al: Alloc](mut buf: Int) for Yield {
    once yield_(v: Int) cont k {
        let z = 0;
        let h = H { r: &mut z };
        put(&mut h, &mut self.buf);
        let r = resume k(());
        *h.r = 1;
        r
    }
}
fn main[al: Alloc]() -> Unit { with g = Gen[al](0) { g.yield_(1) } }
