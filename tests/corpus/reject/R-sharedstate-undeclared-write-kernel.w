// corpus.md §5.R.4 R-sharedstate-undeclared-write-kernel ❌ R-SharedState: R-sharedstate-undeclared-write inside Kernel W: `bump` writes `self.n`, which `H` does not declare `mut`
// The kernel model reads `mut` from the declaration (`HandlerDecl.mutFields`) and reports the write in the handler, as weir does (R-SharedState clause 2, decision 647); before, `weir kernel` dropped `mut` and `KW.check` accepted this program. Static only: one thread, no race.
//~ ERROR R-SharedState @6
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int) for Rd {
    tail peek() { &self.n } tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int { with h = H(1) { let p = h.peek(); let v = *p; h.bump(); v } }
