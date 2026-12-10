// corpus.md §5.K.4 A-loan-inner-suspend ✅ R-Loan An exclusive clause may suspend on a capability it installs itself; only outer S edges break the loan (R-Loan)


//~ OUTCOME value 7
effect Get { tail op get() -> Int; }
handler Slow for Get { tail get() { with io = LocalExecutor { io.readable(); 7 } } }
fn main() -> Int { with g = Slow { g.get() } }
//| effect Get { tail op get() -> Int; }
//| handler Slow for Get { tail get() { with io = LocalExecutor { io.readable(); 7 } } }
//| fn main() -> Int { with g = Slow { g.get() } }
