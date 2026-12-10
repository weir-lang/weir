// corpus.md §5.P.1 A-bound-loan-shared ✅ `pub fn f[e: Rd shared any]() -> Int { let p = e.peek(); e.bump(); *p }` declares `shared` for the loan of `e`'s state across `e.bump()`, and `any` because `S` writes its state plainly

// its token is affine (R-SharedState), so the default bound's inline migration at `e.bump()` would hold it across a migration point (decision 133). `fn o[e: Rd]() -> Int { f[e]() }` passes its own `e` on, so inference narrows `o`'s bound to `shared` too. The `shared` handler `S` satisfies both. Value 2. `S` lends `self.k`, a field it does not declare `mut`, and writes `n`: it lent its `mut` `n`, a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062).
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd shared { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
pub fn f[e: Rd shared any]() -> Int { let p = e.peek(); e.bump(); *p }
fn o[e: Rd]() -> Int { f[e]() }
fn main() -> Int { with h = S(2, 1) { o[h]() } }
