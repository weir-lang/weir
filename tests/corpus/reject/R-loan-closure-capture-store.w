// corpus.md §5.O.7 R-loan-closure-capture-store ❌ R-HandOut, R-Loan

// R-loan-param-referent-store with a closure: `c` stores the loan into its capture `q`, which `f` holds after the call, and then enters `h` (decision 470). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Put { tail op put(m: &mut &Int) -> Unit; }
handler V2[h: Rd] for Put shared { tail put(m: &mut &Int) { *m = h.peek() } }
fn f[a: Put, b: Rd]() -> Int { let y = 0; let q = &y; let c = || -> Unit { a.put(&mut q); b.bump(); }; c(); *q }
fn main() -> Int { with h = H(1) { with w = V2[h] { f[w, h]() } } }
