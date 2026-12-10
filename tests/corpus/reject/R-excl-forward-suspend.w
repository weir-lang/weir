// corpus.md §5.H.4 R-excl-forward-suspend ❌ R-Loan
// An exclusive stage forwards `emit` to the outer `Sink`, borrowing none of its own state there; another task could still enter `Fwd` at that S edge (R-Loan clause 9). Appending `shared` clears it (A-shared-forward-suspend), the machine-applicable fix `--format json` offers.
//~ ERROR R-Loan @7
effect Emit { linear op emit(n: Int) -> Unit; }
handler Sink(mut total: Int) for Emit { linear emit(n: Int) cont k { self.total = self.total +% n; resume k(()) } }
handler Fwd[down: Emit](by: Int) for Emit {
    linear emit(n: Int) cont k { down.emit(n *% self.by); resume k(()) }
}
fn main() -> Unit { with s = Sink(0) { with f = Fwd[s](2) { f.emit(1) } } }
//| handler Fwd(by: Int) for Emit with down: Emit { fn emit(n: Int) { down.emit(n * self.by) } }
