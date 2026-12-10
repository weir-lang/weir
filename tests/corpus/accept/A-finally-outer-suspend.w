// corpus.md §5.K.4 A-finally-outer-suspend ✅ R-Loan `finally` holds no receiver loan, so it may suspend through an outer capability (R-Loan)


//~ OUTCOME value ()
//~ TRACE tick
effect Tick { tail op tick() -> Unit; }
handler Ticker[io: Io] for Tick { tail tick() { event("tick") } finally { io.readable() } }
fn run[io: Io]() -> Unit { with t = Ticker[io] { t.tick() } }
fn main() -> Unit { with io = LocalExecutor { run[io]() } }
//| effect Tick { tail op tick() -> Unit; }
//| handler Ticker[io: Io] for Tick { tail tick() { event("tick") } finally { io.readable() } }
//| fn run[io: Io]() -> Unit { with t = Ticker[io] { t.tick() } }
//| fn main() -> Unit { with io = LocalExecutor { run[io]() } }
