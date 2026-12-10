// corpus.md §5.H.4 A-excl-reenter ✅ R-Loan

// Resuming hands off the loan. The resumed body yields again, which enters the same clause. The receiver-loan monitor must not fire.
//~ OUTCOME value ()
//~ TRACE y, y, y
effect Yield { once op yield_(v: Int) -> Unit; }
handler Collect(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; event("y"); resume k(()) }
}
fn gen[y: Yield, al: Alloc](i: Int) -> Unit { if i < 3 { y.yield_(i); gen[y, al](i +% 1) } else { () } }
fn main[al: Alloc]() -> Unit { with c = Collect(0) { gen[c, al](0) } }
//| handler Collect for Yield<i32> {
//|     once fn yield_(&mut self, v: i32, k: Cont<(), R>) -> R { self.items.push(v); k.resume(()) }
//| }
//| with c = collect() { for i in 0..3 { yield_(i) } }
