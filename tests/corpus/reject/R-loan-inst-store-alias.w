// corpus.md §5.O.7 R-loan-inst-store-alias ❌ R-HandOut, R-Loan

// As R-loan-inst-store through `let a = m`: the clause stores a borrow of `h`'s state into `m`'s referent (decision 277). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Put { tail op put(m: &mut &Int) -> Unit; }
handler V2[h: Rd] for Put { tail put(m: &mut &Int) { let a = m; *a = h.peek() } }
fn main() -> Int { with h = H(1) { with w = V2[h] { let y = 0; let q = &y; w.put(&mut q); h.bump(); *q } } }
