// corpus.md §5.K.207 R-bound-state-borrow-held-till-assigned ❌ R-Bound: a local that borrows an instance's state holds it until it is assigned, and the instance is entered before that
// `q = b.peek()` enters `b` while `q` still has the first borrow. (decision 16725).
//~ ERROR R-Bound @7
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = 1 } }
fn f[b: Rd]() -> Int { let q = b.peek(); q = b.peek(); *q }
fn main() -> Int { with s = S(4, 1) { f[s]() } }
