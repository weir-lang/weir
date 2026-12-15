// corpus.md §5.O.7 R-loan-inst-shared-wrapper-store ❌ R-HandOut, R-Loan

// R-loan-inst-store-params with `V2` `shared` (mutation finding `reject-R-loan-inst-store-params-658487`): the borrow of `H`'s state that `V2`'s clause stores through `m` is a loan of the exclusive `h`, whatever `V2`'s receiver (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Put { tail op put(m: &mut &Int) -> Unit; }
handler V2[h: Rd] for Put shared { tail put(m: &mut &Int) { *m = h.peek() } }
fn f[a: Put, b: Rd]() -> Int { let y = 0; let q = &y; a.put(&mut q); b.bump(); *q }
fn main() -> Int { with h = H(1) { with w = V2[h] { f[w, h]() } } }
