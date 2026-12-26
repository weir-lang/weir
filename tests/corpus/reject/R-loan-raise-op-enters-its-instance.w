// corpus.md §5.S.2 R-loan-raise-op-enters-its-instance ❌ R-Loan: a `raise` op's clause runs as any other's: what it is handed, and its capability, are judged where it is performed
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
effect Out { raise op put(p: &mut Int) -> !; tail op nop() -> Int; }
effect Rd { raise op stop(p: &Int) -> !; tail op peek() -> &Int; }
handler H(mut q: &mut Int) for Out { raise put(p: &mut Int) { *self.q = 2; 1 } tail nop() { 0 } }
handler S(n: Int) for Rd { raise stop(p: &Int) { 1 } tail peek() { &self.n } }
fn lent() -> Int { let n = 0; with h = H(&mut n) { h.put(&mut n) } }
fn read() -> Int { let n = 0; let m = 1; let r = &3; with h = H(&mut n) { r = &n; if *r == 0 { h.put(&mut m) } else { () }; *r } }
fn state[s: Rd]() -> Int { let r = s.peek(); s.stop(r) }
fn main() -> Int { lent() +% read() +% with s = S(1) { state[s]() } }
