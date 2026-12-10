// corpus.md §5.H.4 A-shared-forward-suspend ✅ R-Loan (Mode)
// R-excl-forward-suspend with `Fwd` `shared`: at the outer S edge no borrow of `self` is live, so another task entering `Fwd` conflicts with nothing.
//~ OUTCOME value ()
//~ TRACE sink
effect Emit { linear op emit(n: Int) -> Unit; }
handler Sink(mut total: Int) for Emit { linear emit(n: Int) cont k { event("sink"); self.total = self.total +% n; resume k(()) } }
handler Fwd[down: Emit](by: Int) for Emit shared {
    linear emit(n: Int) cont k { down.emit(n *% self.by); resume k(()) }
}
fn main() -> Unit { with s = Sink(0) { with f = Fwd[s](2) { f.emit(1) } } }
//| handler Fwd(by: Int): shared for Emit with down: Emit { fn emit(n: Int) { down.emit(n * self.by) } }
