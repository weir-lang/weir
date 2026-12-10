// corpus.md §5.L.1 A-loan-block-tail-dead ✅ R-Loan

// As R-loan-block-tail, but `slot` is dead at `resume` (`value ()`).
//~ OUTCOME value ()
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen(mut buf: Int) for Yield {
    once yield_(v: Int) cont k {
        let slot = { let q = &mut self.buf; q };
        *slot = v;
        resume k(())
    }
}
fn main() -> Unit { with g = Gen(0) { g.yield_(1) } }
