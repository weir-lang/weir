// corpus.md §5.O.7 A-loan-closure-capture-enter-then-store ✅ R-loan-closure-capture-store's neighbour: the closure enters `h` before `a.put` stores the loan into its capture (decision 470)

// Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect Put { tail op put(m: &mut &Int) -> Unit; }
handler V2[h: Rd] for Put shared { tail put(m: &mut &Int) { *m = h.peek() } }
fn f[a: Put, b: Rd]() -> Int { let y = 0; let q = &y; let c = || -> Unit { b.bump(); a.put(&mut q); }; c(); *q }
fn main() -> Int { with h = H(1, 0) { with w = V2[h] { f[w, h]() } } }
