// corpus.md §5.O.7 A-loan-param-referent-enter-then-store ✅ R-loan-param-referent-store-same's neighbour: `g` enters `b` before it stores the loan into `*q`, so no entry follows the loan (decision 470)

// Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
fn g[b: Rd](q: &mut &Int) -> Unit { b.bump(); *q = b.peek(); }
fn f[b: Rd]() -> Int { let y = 0; let q = &y; g[b](&mut q); *q }
fn main() -> Int { with h = H(1, 0) { f[h]() } }
