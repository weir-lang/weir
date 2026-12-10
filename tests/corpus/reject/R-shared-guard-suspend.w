// corpus.md §5.M.3 R-shared-guard-suspend ❌ R-Loan, R-SharedState

// A `shared` clause holds a guard `g` of its state across an outer capability's S
// edge, where another task could enter the clause and take the same state. No monitor.
//~ ERROR R-Loan @9
//~ ERROR R-SharedState @9
effect Get { once op get() -> Int; }
handler H[io: Io](mut n: Int) for Get shared {
    once get() cont k { let g = &mut self.n; let u = io.readable() on_abort { cancel k }; let v = *g; resume k(v) }
}
fn main() -> Int { with io = LocalExecutor { with h = H[io](1) { h.get() } } }
