// corpus.md §5.O.7 A-loan-param-referent-store-shared ✅ R-loan-param-referent-store-same's neighbour: `S` is `shared`, so the shared loan `g` stores into `*q` conflicts with no use, including `b.get()` after it (Mode; decision 470)

// Value 2.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op get() -> Int; }
handler S(n: Int) for Rd shared { tail peek() { &self.n } tail get() { self.n } }
fn g[b: Rd](q: &mut &Int) -> Int { *q = b.peek(); b.get() }
fn f[b: Rd]() -> Int { let y = 0; let q = &y; let r = g[b](&mut q); *q +% r }
fn main() -> Int { with s = S(1) { f[s]() } }
